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

use crate::ast::{Claim, Expr, Rel};
use crate::rational::Rational;
use std::collections::BTreeMap;
use std::io::Write;
use std::process::Command;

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
/// 该目录应包含 `Mathlib.olean` 或 `Mathlib/` 子目录（即 lake 构建产物
/// `.lake/build/lib` 或预编译 cache 解压后的根）。找不到返回 None——
/// 此时 DMVK 严格降级到核心库策略，绝不伪造 PROVEN。
pub fn mathlib_path() -> Option<String> {
    if let Ok(p) = std::env::var("DMVK_MATHLIB") {
        let path = std::path::Path::new(&p);
        if path.exists() {
            // 确认是真的 Mathlib 根：含 Mathlib.olean 或 Mathlib/ 目录
            let has_olean = path.join("Mathlib.olean").exists();
            let has_dir = path.join("Mathlib").is_dir();
            if has_olean || has_dir {
                return Some(p);
            }
        }
    }
    None
}

/// 探测 Mathlib 是否真正可用：用 lean 内核编译一句 `import Mathlib`。
/// 只有实际编译通过才返回 true——不靠路径猜测，杜绝误报 PROVEN。
pub fn mathlib_available() -> bool {
    let bin = match lean_binary() {
        Some(b) => b,
        None => return false,
    };
    let ml = match mathlib_path() {
        Some(m) => m,
        None => return false,
    };
    let dir = std::env::temp_dir().join(format!("dmvk_ml_probe_{}", std::process::id()));
    if std::fs::create_dir_all(&dir).is_err() {
        return false;
    }
    let file = dir.join("probe.lean");
    if std::fs::write(&file, "import Mathlib\n#check Nat.add_comm\n").is_err() {
        return false;
    }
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
fn collect_vars(claim: &Claim) -> Result<BTreeMap<String, String>, String> {
    let mut syms = BTreeMap::new();
    claim.lhs.free_symbols(&mut syms);
    claim.rhs.free_symbols(&mut syms);
    let mut out = BTreeMap::new();
    for s in syms.keys() {
        if matches!(s.as_str(), "pi" | "PI" | "Pi" | "e" | "E") {
            return Err(format!("常数 {} 超出核心库范围", s));
        }
        let id = lean_ident(s).ok_or_else(|| format!("变量名 {} 不是合法 Lean 标识符", s))?;
        out.insert(s.clone(), id);
    }
    Ok(out)
}

/// 生成 Lean 源码。`tactic` 是要尝试的证明策略。
fn build_source(claim: &Claim, tactic: &str, use_int: bool, use_mathlib: bool) -> Result<String, String> {
    let vars = collect_vars(claim)?;
    let (l, li) = match translate(&claim.lhs, &vars) {
        Translatable::Ok(s, i) => (s, i),
        Translatable::Unsupported(m) => return Err(m),
    };
    let (r, ri) = match translate(&claim.rhs, &vars) {
        Translatable::Ok(s, i) => (s, i),
        Translatable::Unsupported(m) => return Err(m),
    };
    if !use_int && (!li || !ri) && !use_mathlib {
        return Err("含分数系数，核心库策略不适用（需 Mathlib）".into());
    }

    let ty = if use_int { "Int" } else { "Rat" };
    let binders: Vec<String> = vars.values().map(|v| format!("({} : {})", v, ty)).collect();
    let binder_str = if binders.is_empty() {
        String::new()
    } else {
        format!("{} ", binders.join(" "))
    };

    // 两侧都显式标注类型，避免无变量时类型无法推断
    // 有 Mathlib 时显式 import，才能用 ring/norm_num/field_simp
    let import_line = if use_mathlib {
        "import Mathlib\n"
    } else {
        ""
    };
    Ok(format!(
        "{}-- 由 DMVK 生成，交由 Lean 4 内核独立检查\ntheorem dmvk_thm {} : ({} : {}) {} ({} : {}) := by {}\n",
        import_line,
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
fn run_lean(bin: &str, source: &str, mathlib: Option<&str>) -> Result<(bool, String), String> {
    let dir = std::env::temp_dir().join(format!("dmvk_lean_{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("创建临时目录失败：{}", e))?;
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
    let out = cmd.output().map_err(|e| format!("调用 lean 失败：{}", e))?;
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    let combined = format!("{}{}", stdout, stderr);
    let ok = out.status.success() && !combined.contains("error:");
    let _ = std::fs::remove_file(&file);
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
pub fn prove(claim: &Claim) -> LeanResult {
    let bin = match lean_binary() {
        Some(b) => b,
        None => return LeanResult::fail("未找到 lean 可执行文件（设置 DMVK_LEAN）"),
    };

    // 探测 Mathlib：只有真实编译通过 `import Mathlib` 才启用增强策略。
    // 探测失败则严格降级到核心库策略，绝不伪造 PROVEN。
    let ml = mathlib_path();
    let use_mathlib = ml.is_some() && mathlib_available();
    let ml_ref = ml.as_deref();

    // 核心库策略（始终可用）
    //   omega  —— 整数线性算术；simp —— 基础重写；decide —— 闭项；rfl —— 定义性相等
    // Mathlib 策略（仅探测通过时）：ring/norm_num/field_simp —— 非线性多项式与有理函数
    let tactics_int_core = ["omega", "simp", "decide", "rfl"];
    let tactics_rat_core = ["simp", "rfl"];
    let tactics_int_ml = ["ring", "norm_num", "omega", "simp", "field_simp", "rfl"];
    let tactics_rat_ml = ["ring", "norm_num", "field_simp", "simp", "rfl"];

    let mut last_src = String::new();
    let mut last_out = String::new();

    for use_int in [true, false] {
        let tactics: &[&str] = if use_mathlib {
            if use_int { &tactics_int_ml } else { &tactics_rat_ml }
        } else {
            if use_int { &tactics_int_core } else { &tactics_rat_core }
        };
        for t in tactics {
            let src = match build_source(claim, t, use_int, use_mathlib) {
                Ok(s) => s,
                Err(_) => continue,
            };
            match run_lean(&bin, &src, ml_ref) {
                Ok((true, out)) => {
                    let lib = if use_mathlib { "Mathlib" } else { "核心库" };
                    return LeanResult {
                        ok: true,
                        tactic: format!("{} ({}, {})", t, if use_int { "Int" } else { "Rat" }, lib),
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
    assignment: &[(String, Rational)],
) -> LeanResult {
    let bin = match lean_binary() {
        Some(b) => b,
        None => return LeanResult::fail("未找到 lean 可执行文件"),
    };
    let mut subst: BTreeMap<String, Rational> = BTreeMap::new();
    for (k, v) in assignment {
        subst.insert(k.clone(), v.clone());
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
    let use_int = li && ri;
    let ty = if use_int { "Int" } else { "Rat" };
    let tactic = if use_int { "decide" } else { "norm_num" };

    // 反例命题是"关系不成立"
    let neg_rel = match claim.rel {
        Rel::Eq => "≠",
        Rel::Ne => "=",
        Rel::Lt => "≥",
        Rel::Le => ">",
        Rel::Gt => "≤",
        Rel::Ge => "<",
    };
    let src = format!(
        "-- 由 DMVK 生成：独立复核反例\ntheorem dmvk_ce : ({} : {}) {} ({} : {}) := by {}\n",
        ls, ty, neg_rel, rs, ty, tactic
    );
    match run_lean(&bin, &src, None) {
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
        let vars = collect_vars(&p.claim).unwrap();
        let (l, _) = match translate(&p.claim.lhs, &vars) {
            Translatable::Ok(s, i) => (s, i),
            Translatable::Unsupported(m) => panic!("{}", m),
        };
        assert!(l.contains("x + 1"), "{}", l);
    }

    #[test]
    fn translate_rejects_transcendental() {
        let p = parse("sin(x) = 0").unwrap();
        let vars = collect_vars(&p.claim).unwrap();
        assert!(matches!(
            translate(&p.claim.lhs, &vars),
            Translatable::Unsupported(_)
        ));
    }

    #[test]
    fn translate_rejects_variable_denominator() {
        let p = parse("1/x = 1").unwrap();
        let vars = collect_vars(&p.claim).unwrap();
        assert!(matches!(
            translate(&p.claim.lhs, &vars),
            Translatable::Unsupported(_)
        ));
    }

    #[test]
    fn source_generation() {
        let p = parse("2 + 3 = 5").unwrap();
        let src = build_source(&p.claim, "decide", true, false).unwrap();
        assert!(src.contains("decide"));
        assert!(src.contains("Int"));
    }

    #[test]
    fn substitution() {
        let p = parse("x + 1 = 3").unwrap();
        let mut m = BTreeMap::new();
        m.insert("x".to_string(), Rational::from_i64(2));
        let e = subst_expr(&p.claim.lhs, &m);
        assert_eq!(e.to_string(), "2 + 1");
    }
}
