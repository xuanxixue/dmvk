//! Lean 4 桥接：把 DMVK 的命题与反例翻译成 Lean 4 源码，
//! 交给**独立的证明内核**复核。
//!
//! 设计原则：
//!   1. DMVK 自身的结论不依赖 Lean；Lean 是**第二实现**的独立复核。
//!   2. 只有 Lean 内核编译通过（退出码 0 且无 error）才可能升级为 PROVEN。
//!   3. 任何翻译失败、策略失败、超时都如实记录，绝不伪造成功。
//!   4. 不依赖 Mathlib：只使用 Lean 4 核心库自带的策略
//!      （rfl / decide / simp / omega）。若运行环境装有 Mathlib，
//!      会额外尝试 ring / norm_num / field_simp。

use crate::ast::{Claim, Ctx, Expr, Rel, Sort};
use crate::rational::Rational;
use std::collections::{BTreeMap, HashMap};
use std::ffi::OsStr;
use std::io::Write;
use std::process::Command;
use std::sync::{atomic::{AtomicU64, Ordering as AtomicOrdering}, Mutex, OnceLock};

static LEAN_RUN_COUNTER: AtomicU64 = AtomicU64::new(0);
static LEAN_PROCESS_GUARD: OnceLock<Mutex<()>> = OnceLock::new();

/// Lean 可执行文件路径（通过环境变量 DMVK_LEAN 配置）
pub fn lean_binary() -> Option<String> {
    if let Ok(p) = std::env::var("DMVK_LEAN") {
        if std::path::Path::new(&p).exists() {
            return Some(p);
        }
    }
    // 常见安装位置（跨平台探测；不存在的路径一律跳过）
    let mut candidates: Vec<String> = vec![
        "/usr/local/bin/lean".to_string(),
        "/usr/bin/lean".to_string(),
    ];
    // elan 默认安装目录（~/.elan/bin）
    if let Ok(home) = std::env::var("HOME").or_else(|_| std::env::var("USERPROFILE")) {
        for bin in [".elan/bin/lean", ".elan/bin/lean.exe"] {
            candidates.push(format!("{}/{}", home, bin));
        }
    }
    for cand in &candidates {
        if std::path::Path::new(cand).exists() {
            return Some(cand.clone());
        }
    }
    // PATH 上查找 lean / lean.exe
    for cmd in ["lean", "lean.exe"] {
        if let Ok(out) = Command::new(cmd).arg("--version").output() {
            if out.status.success() {
                return Some(cmd.to_string());
            }
        }
    }
    None
}

/// Mathlib 的 olean 根目录（通过 DMVK_MATHLIB 环境变量配置）。
///
/// 该目录应为含已构建 Mathlib `Mathlib.olean` 的搜索根，或 Lake 项目根。
/// 找不到构建产物返回 None——
/// 此时 DMVK 严格降级到核心库策略，绝不伪造 PROVEN。
pub fn mathlib_path() -> Option<String> {
    let configured = std::env::var_os("DMVK_MATHLIB")?;
    resolve_mathlib_search_path(&configured)
}

/// Resolve either a direct Lean search root or a Mathlib Lake project root.
/// A Lake project contributes its own build root and every built package root,
/// because Mathlib imports modules from Batteries, Aesop, Qq, and other packages.
fn resolve_mathlib_search_path(configured: &OsStr) -> Option<String> {
    use std::path::PathBuf;

    let mut roots = Vec::<PathBuf>::new();
    let mut add_root = |path: PathBuf| {
        if path.is_dir() && !roots.iter().any(|existing| existing == &path) {
            roots.push(path);
        }
    };

    for entry in std::env::split_paths(configured) {
        if !entry.exists() { continue; }
        let project_root = std::iter::once(entry.as_path())
            .chain(entry.ancestors().skip(1))
            .find(|ancestor| ancestor.join(".lake/packages").is_dir());
        if let Some(project_root) = project_root {
            let main_lib = project_root.join(".lake/build/lib/lean");
            if main_lib.join("Mathlib.olean").is_file() { add_root(main_lib); }
            if let Ok(packages) = std::fs::read_dir(project_root.join(".lake/packages")) {
                for package in packages.flatten() {
                    add_root(package.path().join(".lake/build/lib/lean"));
                }
            }
            // A Lake project root contains Mathlib source files too. Do not add
            // that root itself: Lean must resolve imports from compiled `.olean`
            // trees below `.lake/build/lib/lean`.
            continue;
        }

        // For a standalone Lean search root, require the compiled umbrella
        // module. A source-only `Mathlib/` directory is not a valid import root.
        if entry.join("Mathlib.olean").is_file() { add_root(entry); }
    }

    drop(add_root);
    if roots.is_empty() { return None; }
    std::env::join_paths(roots).ok().map(|joined| joined.to_string_lossy().into_owned())
}

#[cfg(test)]
mod mathlib_path_tests {
    use super::resolve_mathlib_search_path;
    use std::path::PathBuf;

    #[test]
    fn lake_project_path_includes_mathlib_and_package_build_roots() {
        let root = std::env::temp_dir().join(format!("dmvk_mathlib_path_test_{}", std::process::id()));
        let mathlib_lib = root.join(".lake/build/lib/lean");
        let package_lib = root.join(".lake/packages/batteries/.lake/build/lib/lean");
        // Reproduce a Mathlib source checkout whose root would otherwise be
        // mistaken for a Lean search root and shadow the compiled build tree.
        std::fs::create_dir_all(root.join("Mathlib")).unwrap();
        std::fs::create_dir_all(&mathlib_lib).unwrap();
        std::fs::create_dir_all(&package_lib).unwrap();
        std::fs::write(mathlib_lib.join("Mathlib.olean"), b"probe").unwrap();

        let resolved = resolve_mathlib_search_path(root.as_os_str()).unwrap();
        let paths: Vec<PathBuf> = std::env::split_paths(std::ffi::OsStr::new(&resolved)).collect();
        assert!(!paths.contains(&root));
        assert!(paths.contains(&mathlib_lib));
        assert!(paths.contains(&package_lib));

        std::fs::remove_dir_all(root).unwrap();
    }
}

/// 默认窄导入模块集。完整 `import Mathlib` 在 Windows 上需要映射全部 .olean
/// 文件（数 GB commit charge），在页面文件受限的机器上会因 mmap 失败而探测不过；
/// 窄导入只映射实际使用的策略/定理模块，内存占用小、启动快得多。
/// 可用 `DMVK_MATHLIB_IMPORTS`（逗号/空白分隔模块名）覆盖，或设 `DMVK_MATHLIB_FULL=1` 回到全量导入。
fn mathlib_import_modules(claim: Option<&Claim>) -> Vec<String> {
    if std::env::var_os("DMVK_MATHLIB_FULL").map(|v| v == "1").unwrap_or(false) {
        return vec!["Mathlib".to_string()];
    }
    if let Ok(custom) = std::env::var("DMVK_MATHLIB_IMPORTS") {
        let mods: Vec<String> = custom
            .split(|c: char| c == ',' || c == ';' || c.is_whitespace())
            .filter(|s| !s.is_empty())
            .map(|s| s.to_string())
            .collect();
        if !mods.is_empty() {
            return mods;
        }
    }
    let mut mods = vec![
        "Mathlib.Basic.Real.Basic".to_string(),
        "Mathlib.Tactic.Ring".to_string(),
        "Mathlib.Tactic.NormNum".to_string(),
        "Mathlib.Tactic.Linarith".to_string(),
        "Mathlib.Tactic.FieldSimp".to_string(),
    ];
    if let Some(c) = claim {
        let mut needs_trig = false;
        fn scan(e: &Expr, found: &mut bool) {
            match e {
                Expr::Call(f, args) => {
                    if f == "sin" || f == "cos" { *found = true; }
                    for a in args { scan(a, found); }
                }
                Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) => {
                    scan(a, found); scan(b, found);
                }
                Expr::Neg(a) => scan(a, found),
                _ => {}
            }
        }
        scan(&c.lhs, &mut needs_trig);
        scan(&c.rhs, &mut needs_trig);
        for con in &c.constraints {
            scan(&con.lhs, &mut needs_trig);
            scan(&con.rhs, &mut needs_trig);
        }
        if needs_trig {
            mods.push("Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic".to_string());
        }
    }
    mods
}

pub(crate) fn mathlib_import_source(claim: Option<&Claim>) -> String {
    mathlib_import_modules(claim)
        .iter()
        .map(|m| format!("import {}\n", m))
        .collect()
}

/// 探测 Mathlib 是否真正可用：用 lean 内核编译窄导入语句。
/// 只有实际编译通过才返回 true——不靠路径猜测，杜绝误报 PROVEN。
pub fn mathlib_available() -> bool {
    static PROBE_CACHE: OnceLock<Mutex<HashMap<String, bool>>> = OnceLock::new();
    static PROBE_GUARD: OnceLock<Mutex<()>> = OnceLock::new();

    let bin = match lean_binary() {
        Some(b) => b,
        None => return false,
    };
    let ml = match mathlib_path() {
        Some(m) => m,
        None => return false,
    };
    let import_block = mathlib_import_source(None);
    let cache_key = format!("{}\0{}\0{}", bin, ml, import_block);
    let cache = PROBE_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(entries) = cache.lock() {
        if let Some(available) = entries.get(&cache_key) {
            return *available;
        }
    }
    // Lean/Mathlib import is expensive and can exhaust Windows process or
    // file resources when several HTTP requests probe it at once. Serialize
    // the first probe, then re-check the cache in case another caller won.
    let _probe_guard = PROBE_GUARD.get_or_init(|| Mutex::new(())).lock().ok();
    if let Ok(entries) = cache.lock() {
        if let Some(available) = entries.get(&cache_key) {
            return *available;
        }
    }

    let probe_id = LEAN_RUN_COUNTER.fetch_add(1, AtomicOrdering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dmvk_ml_probe_{}_{}", std::process::id(), probe_id));
    if std::fs::create_dir(&dir).is_err() {
        return false;
    }
    let file = dir.join("probe.lean");
    if std::fs::write(&file, format!("{}#check Nat.add_comm\n", import_block)).is_err() {
        return false;
    }
    let _lean_guard = match LEAN_PROCESS_GUARD.get_or_init(|| Mutex::new(())).lock() {
        Ok(guard) => guard,
        Err(_) => return false,
    };
    let out = Command::new(&bin)
        .arg(&file)
        .env("LEAN_PATH", &ml)
        .output();
    let ok = match out {
        Ok(o) => {
            let combined = format!(
                "{}{}",
                String::from_utf8_lossy(&o.stdout),
                String::from_utf8_lossy(&o.stderr)
            );
            o.status.success() && !combined.contains("error:")
        }
        Err(_) => false,
    };
    let _ = std::fs::remove_file(&file);
    let _ = std::fs::remove_dir(&dir);
    // Cache successful imports only. A failed probe may simply mean the
    // configured Lake build is still being populated in this process.
    if ok {
        if let Ok(mut entries) = cache.lock() {
            entries.insert(cache_key, true);
        }
    }
    ok
}

#[derive(Clone, Debug)]
pub struct LeanResult {
    /// 是否通过内核检查
    pub ok: bool,
    /// 使用的策略
    pub tactic: String,
    /// 生成的源码
    pub source: String,
    /// lean 的输出（截断）
    pub output: String,
    /// 若失败，原因
    pub reason: String,
}

impl LeanResult {
    fn fail(reason: &str) -> LeanResult {
        LeanResult {
            ok: false,
            tactic: String::new(),
            source: String::new(),
            output: String::new(),
            reason: reason.to_string(),
        }
    }
}

/// 可翻译性检查结果
enum Translatable {
    Ok(String, bool), // (表达式源码, 是否整数系数)
    Unsupported(String),
}

fn lean_ident(name: &str) -> Option<String> {
    if name.is_empty() {
        return None;
    }
    let mut chars = name.chars();
    let first = chars.next()?;
    if !(first.is_alphabetic() || first == '_') {
        return None;
    }
    if !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return None;
    }
    // Lean 保留字
    let reserved = [
        "def", "theorem", "example", "lemma", "fun", "let", "in", "if", "then", "else", "match",
        "with", "do", "by", "where", "have", "show", "from", "Type", "Prop", "Sort", "forall",
        "exists", "open", "import", "section", "namespace", "end", "variable", "structure",
        "class", "instance", "inductive", "abbrev", "opaque", "axiom", "constant", "rec",
        "attribute", "macro", "syntax", "elab", "notation", "infix", "prefix", "postfix",
    ];
    if reserved.contains(&name) {
        return None;
    }
    Some(name.to_string())
}

fn rat_lit(q: &Rational) -> String {
    if q.den.is_one() {
        q.num.to_string()
    } else {
        format!("({}/{})", q.num, q.den)
    }
}

/// 把表达式翻译为 Lean 4 源码（无变量除法、无超越函数）。
fn translate(e: &Expr, vars: &BTreeMap<String, String>) -> Translatable {
    translate_ext(e, vars, false)
}

/// `ml_real` 仅在 Real 类型且 Mathlib 探测通过时开启：允许变量除法
/// （由 field_simp + where 非零前提处理，证不出即失败，绝不放宽命题）
/// 与 sin/cos（映射到 Real.sin / Real.cos，导入 Trigonometric.Basic）。
fn translate_ext(e: &Expr, vars: &BTreeMap<String, String>, ml_real: bool) -> Translatable {
    if ml_real {
        match e {
            Expr::Div(a, b) => {
                if let Some(q) = const_q(b) {
                    if q.is_zero() { return Translatable::Unsupported("除数为零".into()); }
                }
                return match (translate_ext(a, vars, true), translate_ext(b, vars, true)) {
                    (Translatable::Ok(x, _), Translatable::Ok(y, _)) => Translatable::Ok(format!("({} / {})", x, y), false),
                    (Translatable::Unsupported(m), _) | (_, Translatable::Unsupported(m)) => Translatable::Unsupported(m),
                };
            }
            Expr::Call(f, args) if (f == "sin" || f == "cos") && args.len() == 1 => {
                return match translate_ext(&args[0], vars, true) {
                    Translatable::Ok(x, _) => {
                        let head = if f == "sin" { "Real.sin" } else { "Real.cos" };
                        Translatable::Ok(format!("({} {})", head, x), false)
                    }
                    u => u,
                };
            }
            _ => {}
        }
    }
    match e {
        Expr::Num(q) => Translatable::Ok(rat_lit(q), q.is_integer()),
        Expr::Sym(s) => match vars.get(s) {
            Some(n) => Translatable::Ok(n.clone(), true),
            None => Translatable::Unsupported(format!("未声明的符号 {}", s)),
        },
        Expr::Neg(a) => match translate(a, vars) {
            Translatable::Ok(s, i) => Translatable::Ok(format!("(-{})", s), i),
            u => u,
        },
        Expr::Add(a, b) => match (translate(a, vars), translate(b, vars)) {
            (Translatable::Ok(x, i1), Translatable::Ok(y, i2)) => {
                Translatable::Ok(format!("({} + {})", x, y), i1 && i2)
            }
            (Translatable::Unsupported(m), _) | (_, Translatable::Unsupported(m)) => {
                Translatable::Unsupported(m)
            }
        },
        Expr::Sub(a, b) => match (translate(a, vars), translate(b, vars)) {
            (Translatable::Ok(x, i1), Translatable::Ok(y, i2)) => {
                Translatable::Ok(format!("({} - {})", x, y), i1 && i2)
            }
            (Translatable::Unsupported(m), _) | (_, Translatable::Unsupported(m)) => {
                Translatable::Unsupported(m)
            }
        },
        Expr::Mul(a, b) => match (translate(a, vars), translate(b, vars)) {
            (Translatable::Ok(x, i1), Translatable::Ok(y, i2)) => {
                Translatable::Ok(format!("({} * {})", x, y), i1 && i2)
            }
            (Translatable::Unsupported(m), _) | (_, Translatable::Unsupported(m)) => {
                Translatable::Unsupported(m)
            }
        },
        Expr::Div(a, b) => {
            // 只允许除以有理常数——变量除法需要 field_simp（Mathlib）
            let den = match const_q(b) {
                Some(q) => q,
                None => {
                    return Translatable::Unsupported(
                        "变量作除数需要 Mathlib 的 field_simp".into(),
                    )
                }
            };
            if den.is_zero() {
                return Translatable::Unsupported("除数为零".into());
            }
            match translate(a, vars) {
                Translatable::Ok(x, _) => {
                    Translatable::Ok(format!("({} / {})", x, rat_lit(&den)), false)
                }
                u => u,
            }
        }
        Expr::Pow(base, exp) => {
            let k = match const_q(exp) {
                Some(q) if q.is_integer() => match q.to_i64() {
                    Some(k) => k,
                    None => return Translatable::Unsupported("指数过大".into()),
                },
                _ => return Translatable::Unsupported("指数不是整数常数".into()),
            };
            if k < 0 {
                return Translatable::Unsupported("负指数需要 field_simp".into());
            }
            if k > 64 {
                return Translatable::Unsupported("指数超过 64".into());
            }
            match translate(base, vars) {
                Translatable::Ok(x, i) => Translatable::Ok(format!("({} ^ {})", x, k), i),
                u => u,
            }
        }
        Expr::Call(f, _) => Translatable::Unsupported(format!("函数 {} 超出核心库范围", f)),
    }
}

fn const_q(e: &Expr) -> Option<Rational> {
    crate::refute::const_rational(e)
}

/// Nat 在 Lean 中对减法、负号和除法使用离散/截断语义。DMVK 的
/// 中间表示仍按有理数代数求值，因此这些操作不能直接生成 Nat 命题。
fn nat_translation_safe(e: &Expr) -> bool {
    match e {
        Expr::Num(q) => !q.is_neg(),
        Expr::Sym(_) => true,
        Expr::Add(a, b) | Expr::Mul(a, b) | Expr::Pow(a, b) => {
            nat_translation_safe(a) && nat_translation_safe(b)
        }
        Expr::Sub(_, _) | Expr::Div(_, _) | Expr::Neg(_) | Expr::Call(_, _) => false,
    }
}

fn rel_op(r: Rel) -> &'static str {
    match r {
        Rel::Eq => "=",
        Rel::Ne => "≠",
        Rel::Lt => "<",
        Rel::Le => "≤",
        Rel::Gt => ">",
        Rel::Ge => "≥",
    }
}

/// 收集自由变量并映射为合法 Lean 标识符
fn collect_vars(claim: &Claim, ctx: &Ctx) -> Result<(BTreeMap<String, String>, Option<Sort>), String> {
    let mut syms = BTreeMap::new();
    claim.lhs.free_symbols(&mut syms);
    claim.rhs.free_symbols(&mut syms);
    let mut out = BTreeMap::new();
    let mut common_sort = None;
    for s in syms.keys() {
        if matches!(s.as_str(), "pi" | "PI" | "Pi" | "e" | "E") {
            return Err(format!("常数 {} 超出核心库范围", s));
        }
        let id = lean_ident(s).ok_or_else(|| format!("变量名 {} 不是合法 Lean 标识符", s))?;
        out.insert(s.clone(), id);
        let sort = ctx.sort_or_real(s);
        if common_sort.map(|previous| previous != sort).unwrap_or(false) {
            return Err("混合变量类型需要显式 Lean coercion，当前不支持；不会降格为其他类型证明".into());
        }
        common_sort = Some(sort);
    }
    Ok((out, common_sort))
}

/// 生成 Lean 源码。`tactic` 是要尝试的证明策略。
fn build_source(claim: &Claim, ctx: &Ctx, tactic: &str, ty: &str, use_mathlib: bool) -> Result<String, String> {
    let (vars, _) = collect_vars(claim, ctx)?;
    let ml_real = use_mathlib && ty == "Real";
    let (l, li) = match translate_ext(&claim.lhs, &vars, ml_real) {
        Translatable::Ok(s, i) => (s, i),
        Translatable::Unsupported(m) => return Err(m),
    };
    let (r, ri) = match translate_ext(&claim.rhs, &vars, ml_real) {
        Translatable::Ok(s, i) => (s, i),
        Translatable::Unsupported(m) => return Err(m),
    };
    let discrete_type = ty == "Int" || ty == "Nat";
    if ty == "Nat" && (!nat_translation_safe(&claim.lhs) || !nat_translation_safe(&claim.rhs)) {
        return Err("Nat 表达式含减法、负号或除法，Lean 截断/离散语义与 DMVK 代数语义不同".into());
    }
    if discrete_type && (!li || !ri) {
        return Err("Int/Nat 命题含有理系数或除法，不能按 Lean 的离散除法语义翻译".into());
    }
    if !use_mathlib && (!li || !ri) {
        return Err("含分数系数，核心库策略不适用（需 Mathlib）".into());
    }

    let mut binders: Vec<String> = vars.values().map(|v| format!("({} : {})", v, ty)).collect();
    for (i, con) in claim.constraints.iter().enumerate() {
        let cl = match translate_ext(&con.lhs, &vars, ml_real) {
            Translatable::Ok(s, ci) => {
                if discrete_type && !ci { return Err("约束含有理系数，不能按离散语义翻译".into()); }
                s
            }
            Translatable::Unsupported(m) => return Err(m),
        };
        let cr = match translate_ext(&con.rhs, &vars, ml_real) {
            Translatable::Ok(s, ci) => {
                if discrete_type && !ci { return Err("约束含有理系数，不能按离散语义翻译".into()); }
                s
            }
            Translatable::Unsupported(m) => return Err(m),
        };
        binders.push(format!("(h{} : ({} : {}) {} ({} : {}))", i, cl, ty, rel_op(con.rel), cr, ty));
    }
    let binder_str = if binders.is_empty() {
        String::new()
    } else {
        format!("{} ", binders.join(" "))
    };

    // 两侧都显式标注类型，避免无变量时类型无法推断
    // 有 Mathlib 时使用窄导入（可用 DMVK_MATHLIB_IMPORTS 覆盖），避免全量 import Mathlib 的 mmap 开销
    let import_line = if use_mathlib {
        mathlib_import_source(Some(claim))
    } else {
        String::new()
    };
    let linter_opts = if tactic.contains("first |") {
        "set_option linter.unreachableTactic false\nset_option linter.unusedTactic false\n"
    } else {
        ""
    };
    Ok(format!(
        "{}{}-- 由 DMVK 生成，交由 Lean 4 内核独立检查\ntheorem dmvk_thm {} : ({} : {}) {} ({} : {}) := by {}\n",
        import_line,
        linter_opts,
        binder_str,
        l,
        ty,
        rel_op(claim.rel),
        r,
        ty,
        tactic
    ))
}

/// 运行 lean 检查单个源码文件
pub(crate) fn run_lean(bin: &str, source: &str, mathlib: Option<&str>) -> Result<(bool, String), String> {
    let run_id = LEAN_RUN_COUNTER.fetch_add(1, AtomicOrdering::Relaxed);
    let dir = std::env::temp_dir().join(format!("dmvk_lean_{}_{}", std::process::id(), run_id));
    std::fs::create_dir(&dir).map_err(|e| format!("创建临时目录失败：{}", e))?;
    let file = dir.join("check.lean");
    {
        let mut f = std::fs::File::create(&file).map_err(|e| format!("写入失败：{}", e))?;
        f.write_all(source.as_bytes())
            .map_err(|e| format!("写入失败：{}", e))?;
    }
    let mut cmd = Command::new(bin);
    cmd.arg(&file);
    if let Some(ml) = mathlib {
        cmd.env("LEAN_PATH", ml);
    }
    // Mathlib imports can map many `.olean.private` files at once. Running
    // multiple Lean processes in parallel is needlessly fragile on machines
    // with constrained Windows commit/handle limits, so serialize the kernel
    // processes while leaving parsing and certificate work concurrent.
    let _lean_guard = LEAN_PROCESS_GUARD.get_or_init(|| Mutex::new(()))
        .lock()
        .map_err(|_| "Lean 进程互斥锁已损坏".to_string())?;
    let out = cmd.output().map_err(|e| format!("调用 lean 失败：{}", e))?;
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let combined = format!("{}{}", stdout, stderr);
    let ok = out.status.success() && !combined.contains("error:");
    let _ = std::fs::remove_file(&file);
    let _ = std::fs::remove_dir(&dir);
    Ok((ok, truncate(&combined, 2000)))
}

fn truncate(s: &str, n: usize) -> String {
    if s.chars().count() <= n {
        s.to_string()
    } else {
        s.chars().take(n).collect::<String>() + " …(截断)"
    }
}

/// 尝试用 Lean 内核证明命题。
pub fn prove(claim: &Claim, ctx: &Ctx) -> LeanResult {
    let bin = match lean_binary() {
        Some(b) => b,
        None => return LeanResult::fail("未找到 lean 可执行文件（设置 DMVK_LEAN）"),
    };

    // 探测 Mathlib：只有真实编译通过 `import Mathlib` 才启用增强策略。
    // 探测失败则严格降级到核心库策略，绝不伪造 PROVEN。
    let ml = mathlib_path();
    let use_mathlib = ml.is_some() && mathlib_available();
    let ml_ref = ml.as_deref();
    let (_, declared_sort) = match collect_vars(claim, ctx) {
        Ok(v) => v,
        Err(e) => return LeanResult::fail(&e),
    };

    // 单次 Lean 进程内按 first-combinator 顺序尝试所有候选策略，
    // 避免每个策略单独启动一次进程并重复映射 olean（原先一次验证常耗时一分钟以上）。
    // 完整执行的策略组合原样写入 theorem 源码的 `by` 后，可由任何人用 Lean 内核独立复核。
    let mut has_trig = false;
    fn scan_trig(e: &Expr, found: &mut bool) {
        match e {
            Expr::Call(f, args) => {
                if f == "sin" || f == "cos" { *found = true; }
                for a in args { scan_trig(a, found); }
            }
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::Div(a, b) | Expr::Pow(a, b) => {
                scan_trig(a, found); scan_trig(b, found);
            }
            Expr::Neg(a) => scan_trig(a, found),
            _ => {}
        }
    }
    scan_trig(&claim.lhs, &mut has_trig);
    scan_trig(&claim.rhs, &mut has_trig);

    let mut last_src = String::new();
    let mut last_out = String::new();

    let type_candidates: Vec<(&str, bool)> = match declared_sort {
        Some(Sort::Real) => vec![("Real", false)],
        Some(Sort::Int) => vec![("Int", true)],
        Some(Sort::Nat) => vec![("Nat", true)],
        None => vec![("Int", true), ("Rat", false)],
    };

    for (ty, discrete_type) in type_candidates {
        let combo: String = if use_mathlib {
            if ty == "Rat" {
                "first | ring | linarith | norm_num | nlinarith | (field_simp <;> ring) | (field_simp <;> done) | (simp <;> done) | rfl".to_string()
            } else if discrete_type {
                "first | ring | omega | norm_num | linarith | nlinarith | (field_simp <;> ring) | (simp <;> done) | rfl".to_string()
            } else if has_trig {
                "first | ring | linarith | nlinarith | norm_num | (simp [Real.sin_sq_add_cos_sq] <;> done) | (field_simp <;> ring) | (field_simp <;> done) | (simp <;> done) | (ring_nf; simp [Real.sin_sq_add_cos_sq] <;> done) | rfl".to_string()
            } else {
                "first | ring | linarith | norm_num | nlinarith | (field_simp <;> ring) | (field_simp <;> done) | (simp <;> done) | (simp <;> ring) | rfl".to_string()
            }
        } else if ty == "Int" || ty == "Nat" {
            "first | omega | decide | (simp <;> done) | rfl".to_string()
        } else {
            "first | (simp <;> done) | rfl".to_string()
        };
        let src = match build_source(claim, ctx, &combo, ty, use_mathlib) {
            Ok(s) => s,
            Err(_) => continue,
        };
        match run_lean(&bin, &src, ml_ref) {
            Ok((true, out)) => {
                let lib = if use_mathlib { "Mathlib" } else { "核心库" };
                return LeanResult {
                    ok: true,
                    tactic: format!("{} ({}, {})", combo, ty, lib),
                    source: src,
                    output: out,
                    reason: String::new(),
                }
            }
            Ok((false, out)) => {
                last_src = src;
                last_out = out;
            }
            Err(e) => return LeanResult::fail(&e),
        }
    }

    LeanResult {
        ok: false,
        tactic: String::new(),
        source: last_src,
        output: last_out,
        reason: if use_mathlib {
            "所有策略（含 Mathlib）均未通过内核检查".to_string()
        } else {
            "所有核心库策略均未通过内核检查（未启用 Mathlib）".to_string()
        },
    }
}

/// 让 Lean 独立复核一个具体反例（全部变量代入数值后的命题）。
pub fn check_counterexample(
    claim: &Claim,
    ctx: &Ctx,
    assignment: &[(String, Rational)],
) -> LeanResult {
    let bin = match lean_binary() {
        Some(b) => b,
        None => return LeanResult::fail("未找到 lean 可执行文件"),
    };
    let mut subst: BTreeMap<String, Rational> = BTreeMap::new();
    for (k, v) in assignment {
        if subst.insert(k.clone(), v.clone()).is_some() {
            return LeanResult::fail("反例对同一变量提供了重复赋值");
        }
    }
    // Counterexample assignments must cover the entire claim, including
    // variables that occur only in assumptions. Otherwise Lean could check a
    // weakened, partially substituted statement.
    let mut syms = BTreeMap::new();
    claim.lhs.free_symbols(&mut syms);
    claim.rhs.free_symbols(&mut syms);
    for constraint in &claim.constraints {
        constraint.lhs.free_symbols(&mut syms);
        constraint.rhs.free_symbols(&mut syms);
    }
    for name in syms.keys() {
        if matches!(name.as_str(), "pi" | "PI" | "Pi" | "e" | "E") {
            return LeanResult::fail("反例含当前 Lean 翻译器不支持的数学常数");
        }
        if !subst.contains_key(name) {
            return LeanResult::fail(&format!("反例缺少变量 {} 的赋值", name));
        }
    }
    if subst.keys().any(|name| !syms.contains_key(name)) {
        return LeanResult::fail("反例含原命题中不存在的变量赋值");
    }
    let mut declared_sort = None;
    for name in syms.keys() {
        let sort = ctx.sort_or_real(name);
        if declared_sort.map(|previous| previous != sort).unwrap_or(false) {
            return LeanResult::fail("反例包含混合变量类型，当前 Lean 复核不支持隐式类型转换");
        }
        declared_sort = Some(sort);
    }
    let sort = declared_sort.unwrap_or(Sort::Int);
    if sort == Sort::Nat {
        if assignment.iter().any(|(_, q)| !q.is_integer() || q.is_neg()) {
            return LeanResult::fail("Nat 反例含有非法的非整数或负数赋值");
        }
        if !nat_translation_safe(&claim.lhs) || !nat_translation_safe(&claim.rhs)
            || claim.constraints.iter().any(|c| !nat_translation_safe(&c.lhs) || !nat_translation_safe(&c.rhs))
        {
            return LeanResult::fail("Nat 表达式含减法、负号或除法，Lean 截断/离散语义与 DMVK 有理语义不同");
        }
    }
    let l = subst_expr(&claim.lhs, &subst);
    let r = subst_expr(&claim.rhs, &subst);
    let empty: BTreeMap<String, String> = BTreeMap::new();
    let (ls, li) = match translate(&l, &empty) {
        Translatable::Ok(s, i) => (s, i),
        Translatable::Unsupported(m) => return LeanResult::fail(&m),
    };
    let (rs, ri) = match translate(&r, &empty) {
        Translatable::Ok(s, i) => (s, i),
        Translatable::Unsupported(m) => return LeanResult::fail(&m),
    };
    let mut constraint_sources = Vec::with_capacity(claim.constraints.len());
    let mut constraints_integer = true;
    for constraint in &claim.constraints {
        let left = subst_expr(&constraint.lhs, &subst);
        let right = subst_expr(&constraint.rhs, &subst);
        let (left, left_integer) = match translate(&left, &empty) {
            Translatable::Ok(s, integer) => (s, integer),
            Translatable::Unsupported(m) => return LeanResult::fail(&m),
        };
        let (right, right_integer) = match translate(&right, &empty) {
            Translatable::Ok(s, integer) => (s, integer),
            Translatable::Unsupported(m) => return LeanResult::fail(&m),
        };
        constraints_integer &= left_integer && right_integer;
        constraint_sources.push(format!("(({} : {}) {} ({} : {}))", left, sort.name(), rel_op(constraint.rel), right, sort.name()));
    }
    let ty = sort.name();
    if (sort == Sort::Int || sort == Sort::Nat) && (!li || !ri || !constraints_integer) {
        return LeanResult::fail("离散类型反例含有理系数或除法，不能按 Lean 的离散语义复核");
    }
    let mathlib = if sort == Sort::Real && mathlib_path().is_some() && mathlib_available() {
        mathlib_path()
    } else {
        None
    };
    let use_mathlib = mathlib.is_some();
    if sort == Sort::Real && !use_mathlib {
        return LeanResult::fail("Real 反例需要可用的 Mathlib norm_num 复核");
    }
    let tactic = if use_mathlib { "first | norm_num | (field_simp <;> norm_num) | (simp <;> done) | rfl" } else { "decide" };

    // 反例命题是"关系不成立"
    let neg_rel = match claim.rel {
        Rel::Eq => "≠",
        Rel::Ne => "=",
        Rel::Lt => "≥",
        Rel::Le => ">",
        Rel::Gt => "≤",
        Rel::Ge => "<",
    };
    let import_line = if use_mathlib { mathlib_import_source(None) } else { String::new() };
    let mut propositions = constraint_sources;
    propositions.push(format!("(({} : {}) {} ({} : {}))", ls, ty, neg_rel, rs, ty));
    let proposition = propositions.join(" ∧ ");
    let src = format!(
        "{}-- 由 DMVK 生成：同时检查反例赋值、约束与被违反关系\ntheorem dmvk_ce : {} := by {}\n",
        import_line, proposition, tactic
    );
    match run_lean(&bin, &src, mathlib.as_deref()) {
        Ok((true, out)) => LeanResult {
            ok: true,
            tactic: tactic.to_string(),
            source: src,
            output: out,
            reason: String::new(),
        },
        Ok((false, out)) => LeanResult {
            ok: false,
            tactic: tactic.to_string(),
            source: src,
            output: out,
            reason: "Lean 内核未接受该反例".to_string(),
        },
        Err(e) => LeanResult::fail(&e),
    }
}

/// 把变量替换为具体有理数
pub fn subst_expr(e: &Expr, subst: &BTreeMap<String, Rational>) -> Expr {
    match e {
        Expr::Num(q) => Expr::Num(q.clone()),
        Expr::Sym(s) => match subst.get(s) {
            Some(q) => Expr::Num(q.clone()),
            None => Expr::Sym(s.clone()),
        },
        Expr::Add(a, b) => Expr::add(
            subst_expr(a, subst),
            subst_expr(b, subst),
        ),
        Expr::Sub(a, b) => Expr::sub(subst_expr(a, subst), subst_expr(b, subst)),
        Expr::Mul(a, b) => Expr::mul(subst_expr(a, subst), subst_expr(b, subst)),
        Expr::Div(a, b) => Expr::div(subst_expr(a, subst), subst_expr(b, subst)),
        Expr::Pow(a, b) => Expr::pow(subst_expr(a, subst), subst_expr(b, subst)),
        Expr::Neg(a) => Expr::neg(subst_expr(a, subst)),
        Expr::Call(f, args) => {
            Expr::Call(f.clone(), args.iter().map(|a| subst_expr(a, subst)).collect())
        }
    }
}

/// 探测 Lean 是否可用及其版本
pub fn probe() -> String {
    match lean_binary() {
        None => "未安装（设置环境变量 DMVK_LEAN 指向 lean.exe）".to_string(),
        Some(b) => match Command::new(&b).arg("--version").output() {
            Ok(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(),
            Err(e) => format!("调用失败：{}", e),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    #[test]
    fn ident_validation() {
        assert!(lean_ident("x").is_some());
        assert!(lean_ident("x_1").is_some());
        assert!(lean_ident("1x").is_none());
        assert!(lean_ident("theorem").is_none());
        assert!(lean_ident("a b").is_none());
    }

    #[test]
    fn translate_polynomial() {
        let p = parse("(x+1)*(x-1) = x^2-1").unwrap();
        let (vars, _) = collect_vars(&p.claim, &p.ctx).unwrap();
        let (l, _) = match translate(&p.claim.lhs, &vars) {
            Translatable::Ok(s, i) => (s, i),
            Translatable::Unsupported(m) => panic!("{}", m),
        };
        assert!(l.contains("x + 1"), "{}", l);
    }

    #[test]
    fn translate_rejects_transcendental() {
        let p = parse("sin(x) = 0").unwrap();
        let (vars, _) = collect_vars(&p.claim, &p.ctx).unwrap();
        assert!(matches!(
            translate(&p.claim.lhs, &vars),
            Translatable::Unsupported(_)
        ));
    }

    #[test]
    fn translate_rejects_variable_denominator() {
        let p = parse("1/x = 1").unwrap();
        let (vars, _) = collect_vars(&p.claim, &p.ctx).unwrap();
        assert!(matches!(
            translate(&p.claim.lhs, &vars),
            Translatable::Unsupported(_)
        ));
    }

    #[test]
    fn source_generation() {
        let p = parse("2 + 3 = 5").unwrap();
        let src = build_source(&p.claim, &p.ctx, "decide", "Int", false).unwrap();
        assert!(src.contains("decide"));
        assert!(src.contains("Int"));
    }

    #[test]
    fn source_generation_preserves_default_real_sort() {
        let p = parse("x^2 + 1 = 2").unwrap();
        let src = build_source(&p.claim, &p.ctx, "ring", "Real", true).unwrap();
        assert!(src.contains("(x : Real)"), "{}", src);
        assert!(src.contains(" : Real)"));
    }

    #[test]
    fn mixed_declared_sorts_are_rejected_for_lean_translation() {
        let p = parse("var x : Real, n : Int  x + n = x + n").unwrap();
        let error = collect_vars(&p.claim, &p.ctx).unwrap_err();
        assert!(error.contains("混合变量类型"), "{}", error);
    }

    #[test]
    fn nat_subtraction_is_not_translated_with_lean_truncating_semantics() {
        let parsed = parse("var n : Nat  (n-1)+1 = n").unwrap();
        let result = build_source(&parsed.claim, &parsed.ctx, "ring", "Nat", true);
        assert!(result.unwrap_err().contains("Nat 表达式含减法"));
    }

    #[test]
    fn substitution() {
        let p = parse("x + 1 = 3").unwrap();
        let mut m = BTreeMap::new();
        m.insert("x".to_string(), Rational::from_i64(2));
        let e = subst_expr(&p.claim.lhs, &m);
        assert_eq!(e.to_string(), "2 + 1");
    }

    #[test]
    fn counterexample_replay_includes_and_checks_constraints() {
        if std::env::var_os("DMVK_LEAN").is_none() || std::env::var_os("DMVK_MATHLIB").is_none() {
            eprintln!("skipping external Lean counterexample integration: Lean or Mathlib is unset");
            return;
        }
        let parsed = parse("x^2 = 0 where x != 0").unwrap();
        let checked = check_counterexample(
            &parsed.claim,
            &parsed.ctx,
            &[("x".to_string(), Rational::from_i64(1))],
        );
        assert!(checked.ok, "Lean should check the constraint and violated claim: {}", checked.output);
        assert!(checked.source.contains("!=") || checked.source.contains("≠"), "{}", checked.source);
        assert!(checked.source.contains("∧"), "constraints must be part of the checked proposition: {}", checked.source);
    }

    #[test]
    fn counterexample_replay_rejects_assignment_that_violates_constraint() {
        if std::env::var_os("DMVK_LEAN").is_none() || std::env::var_os("DMVK_MATHLIB").is_none() {
            eprintln!("skipping external Lean counterexample integration: Lean or Mathlib is unset");
            return;
        }
        let parsed = parse("x^2 = 0 where x != 0").unwrap();
        let checked = check_counterexample(
            &parsed.claim,
            &parsed.ctx,
            &[("x".to_string(), Rational::zero())],
        );
        assert!(!checked.ok, "an assignment outside the constrained domain cannot certify a counterexample");
    }

    #[test]
    fn counterexample_replay_rejects_missing_constraint_variable() {
        let parsed = parse("x^2 = x where y > 0").unwrap();
        let checked = check_counterexample(
            &parsed.claim,
            &parsed.ctx,
            &[("x".to_string(), Rational::from_i64(2))],
        );
        assert!(!checked.ok);
        assert!(checked.reason.contains("缺少变量 y"), "{}", checked.reason);
    }

    #[test]
    fn configured_mathlib_proves_nonlinear_polynomial_identity() {
        if std::env::var_os("DMVK_LEAN").is_none() || std::env::var_os("DMVK_MATHLIB").is_none() {
            eprintln!("skipping external Mathlib integration: DMVK_LEAN or DMVK_MATHLIB is unset");
            return;
        }

        assert!(mathlib_available(), "configured Mathlib must pass the import probe");
        let parsed = parse("x^2 + 2*x + 1 = (x+1)^2").unwrap();
        let result = prove(&parsed.claim, &parsed.ctx);
        assert!(result.ok, "Lean rejected the generated proof: {}", result.output);
        assert!(result.tactic.contains("Mathlib"), "{}", result.tactic);
        assert!(result.source.contains("import Mathlib"), "{}", result.source);
        assert!(result.source.contains("(x : Real)"), "{}", result.source);
        assert!(result.tactic.contains("ring"), "{}", result.tactic);
        assert!(crate::mcp::capabilities_public().contains("Mathlib 可用"));
    }
}
