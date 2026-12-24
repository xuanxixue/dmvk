//! DMVK 命令行入口。
//!
//! 用法：
//!   dmvk verify "<命题>"        验证单个命题
//!   dmvk serve [--port N]       启动本地界面
//!   dmvk ledger [--verify]      查看 / 校验审计链
//!   dmvk selftest               运行内置验收测试
//!   dmvk lean                   探测 Lean 4 环境

use dmvk::cert::Ledger;
use dmvk::kernel::{self, Options};
use dmvk::now_iso;
use dmvk::parser::MAX_INPUT_BYTES;
use std::path::PathBuf;

fn default_ledger() -> PathBuf {
    if let Ok(p) = std::env::var("DMVK_LEDGER") {
        return PathBuf::from(p);
    }
    let mut p = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    p.push("dmvk-ledger.jsonl");
    p
}

fn default_ui() -> PathBuf {
    if let Ok(p) = std::env::var("DMVK_UI") {
        return PathBuf::from(p);
    }
    let mut p = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    p.push("ui");
    p.push("index.html");
    p
}

fn cmd_verify(input: &str, use_lean: bool) {
    if input.len() > MAX_INPUT_BYTES {
        eprintln!("输入超过 {} 字节上限", MAX_INPUT_BYTES);
        std::process::exit(2);
    }
    let opts = Options { use_lean, max_points: 4000 };
    let rep = kernel::verify(input, &opts);
    println!("命题  : {}", input);
    println!("结论  : {}", rep.verdict.name());
    println!("说明  : {}", rep.headline);
    println!("证书  : {}", rep.cert.fingerprint());
    if !rep.cert.domain.is_empty() {
        println!("定义域: {}", rep.cert.domain.join(" ; "));
    }
    if let Some(ce) = &rep.cert.counterexample {
        let asg: Vec<String> = ce
            .assignment
            .iter()
            .map(|(k, v)| format!("{}={}", k, v))
            .collect();
        println!("反例  : {}", asg.join(", "));
        println!(
            "差区间: [{}, {}]（严格不含 0）",
            ce.diff_interval.0, ce.diff_interval.1
        );
    }
    println!("\n判定步骤:");
    for s in &rep.cert.steps {
        println!("  - {}", s);
    }
    if let Some(src) = &rep.cert.lean_source {
        if !src.is_empty() {
            println!("\nLean 源码:");
            for line in src.lines() {
                println!("  {}", line);
            }
        }
        let out = rep.cert.lean_output.as_deref().unwrap_or("");
        println!(
            "Lean 内核: {}",
            if out.trim().is_empty() {
                "通过（无诊断输出）"
            } else {
                out
            }
        );
    }

    let lp = default_ledger();
    match Ledger::open(&lp) {
        Ok(mut lg) => {
            if let Err(e) = lg.append(input, rep.verdict.name(), &rep.cert.fingerprint(), &now_iso())
            {
                eprintln!("审计写入失败：{}", e);
            } else {
                println!("\n已写入审计链 #{} ({})", lg.count() - 1, lp.display());
            }
        }
        Err(e) => eprintln!("审计账本损坏，拒绝写入：{}", e),
    }
}

/// 内置验收测试：覆盖定义域陷阱、伪造结果、资源上限、非法输入。
fn cmd_selftest(use_lean: bool) -> i32 {
    struct Case {
        input: &'static str,
        accept: &'static [&'static str],
        note: &'static str,
    }
    let cases = [
        Case { input: "sin(x)^2 + cos(x)^2 = 1", accept: &["EXACT", "PROVEN"], note: "毕达哥拉斯" },
        Case { input: "sin(2*x) = 2*sin(x)*cos(x)", accept: &["EXACT", "PROVEN"], note: "倍角" },
        Case { input: "sin(x+y) = sin(x)*cos(y)+cos(x)*sin(y)", accept: &["EXACT", "PROVEN"], note: "和角" },
        Case { input: "(x^2-1)/(x-1) = x+1", accept: &["CONDITIONAL"], note: "定义域陷阱" },
        Case { input: "(x^2-1)/(x-1) = x+1 where x != 1", accept: &["EXACT", "PROVEN"], note: "约束消除陷阱" },
        Case { input: "sin(x)^2 + cos(x)^2 = 2", accept: &["REFUTED"], note: "假恒等式" },
        Case { input: "x^2 = x", accept: &["REFUTED"], note: "假命题" },
        Case { input: "sqrt(2)^2 = 2", accept: &["EXACT", "PROVEN"], note: "根式" },
        Case { input: "sqrt(x)^2 = x", accept: &["CONDITIONAL"], note: "根式定义域" },
        Case { input: "exp(x)*exp(-x) = 1", accept: &["EXACT", "PROVEN"], note: "指数合并" },
        Case { input: "e = exp(1)", accept: &["EXACT", "PROVEN"], note: "常数识别" },
        Case { input: "tan(x)*cos(x) = sin(x)", accept: &["CONDITIONAL"], note: "tan 定义域不可约去" },
        Case { input: "1/0 = 1", accept: &["UNKNOWN", "INVALID", "REFUTED"], note: "除零" },
        Case { input: "frobnicate(x) = 1", accept: &["INVALID"], note: "未知函数" },
        Case { input: "x = ", accept: &["INVALID"], note: "语法错误" },
        Case { input: "asin(x)+acos(x) = pi/2", accept: &["UNKNOWN", "REFUTED"], note: "不可判定" },
        Case { input: "abs(x) = x", accept: &["REFUTED"], note: "区间反例" },
        Case { input: "1 < 2", accept: &["EXACT", "PROVEN"], note: "常数不等式" },
        Case { input: "2 < 1", accept: &["REFUTED"], note: "假不等式" },
        Case { input: "x^2 + 1 > 0", accept: &["UNKNOWN", "REFUTED"], note: "非线性不等式" },
        Case { input: "ln(x) - ln(x) = 0", accept: &["CONDITIONAL"], note: "对数定义域" },
    ];

    let opts = Options { use_lean, max_points: 3000 };
    let mut pass = 0;
    let mut fail = 0;
    println!("{:<46} {:<13} {:<13} {}", "命题", "实际", "期望", "说明");
    println!("{}", "-".repeat(100));
    for c in &cases {
        let r = kernel::verify(c.input, &opts);
        let got = r.verdict.name();
        let ok = c.accept.contains(&got);
        if ok {
            pass += 1;
        } else {
            fail += 1;
        }
        println!(
            "{:<46} {:<13} {:<13} {}{}",
            truncate(c.input, 44),
            got,
            c.accept.join("|"),
            c.note,
            if ok { "" } else { "   <<< 不符" }
        );
    }
    println!("{}", "-".repeat(100));
    println!("内核判定通过 {} / {}，失败 {}", pass, cases.len(), fail);

    // 扩展模块自检（微分 / 矩阵 / 求根 / 积分 / 量纲 / 数论）
    println!("\n扩展模块自检:");
    let mut ext_fail = 0;
    let chk = |name: &str, ok: bool| {
        println!("  [{}] {}", if ok { "OK" } else { "FAIL" }, name);
        if !ok { 1 } else { 0 }
    };
    ext_fail += chk("符号微分 d²(x³)/dx² = 6x", {
        let e = dmvk::parser::parse("x^3 = 0").unwrap().claim.lhs;
        dmvk::calculus::diff_n(&e, "x", 2).unwrap().expr.to_string() == "6*x"
    });
    ext_fail += chk("精确行列式 |1 2;3 4| = -2", {
        dmvk::matrix::parse_matrix("1,2;3,4").unwrap().det().unwrap()
            == dmvk::rational::Rational::from_i64(-2)
    });
    ext_fail += chk("多项式求根 x²-5x+6 = {2,3}", {
        let e = dmvk::parser::parse("x^2-5*x+6 = 0").unwrap().claim.lhs;
        let r = dmvk::analysis::solve_polynomial(&e, "x").unwrap();
        r.contains(&dmvk::rational::Rational::from_i64(2))
            && r.contains(&dmvk::rational::Rational::from_i64(3))
    });
    ext_fail += chk("积分求导交叉验证 ∫sin = -cos", {
        let e = dmvk::parser::parse("sin(x) = 0").unwrap().claim.lhs;
        dmvk::analysis::verify_integral(&e, "x").unwrap_or(false)
    });
    ext_fail += chk("量纲检查拦住 E=m*v", {
        let mut env = dmvk::units::DimEnv::new();
        env.declare("E", dmvk::units::parse_dim("M*L^2*T^-2").unwrap());
        env.declare("m", dmvk::units::parse_dim("M").unwrap());
        env.declare("v", dmvk::units::parse_dim("L/T").unwrap());
        let l = dmvk::parser::parse("m*v = 0").unwrap().claim.lhs;
        let r = dmvk::parser::parse("E = 0").unwrap().claim.lhs;
        !dmvk::units::check_equation(&l, &r, &env).unwrap().ok
    });
    ext_fail += chk("素性测试 2^61-1", {
        let n = dmvk::bigint::BigInt::from_i64(2).pow(61) - dmvk::bigint::BigInt::one();
        dmvk::numbertheory::is_prime(&n).is_prime
    });

    let total_fail = fail + ext_fail;
    if total_fail == 0 {
        println!("\n全部验收通过。");
        0
    } else {
        println!("\n存在 {} 项失败。", total_fail);
        1
    }
}

/// 批量验证：每行一条命题（# 开头为注释）
fn cmd_batch(path: &str, use_lean: bool, as_json: bool) -> i32 {
    let data = match std::fs::read_to_string(path) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("读取失败：{}", e);
            return 1;
        }
    };
    let opts = Options { use_lean, max_points: 3000 };
    let mut rows = Vec::new();
    let mut pass = 0;
    let mut fail = 0;
    for line in data.lines() {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        let rep = kernel::verify(t, &opts);
        let fp = rep.cert.fingerprint();
        let lp = default_ledger();
        if let Ok(mut lg) = Ledger::open(&lp) {
            let _ = lg.append(t, rep.verdict.name(), &fp, &now_iso());
        }
        rows.push((t.to_string(), rep.verdict.name().to_string(), fp, rep.headline));
        if rep.verdict.is_positive() {
            pass += 1;
        } else {
            fail += 1;
        }
    }
    if as_json {
        let items: Vec<String> = rows.iter().map(|(input, v, fp, h)| {
            format!(
                "{{\"input\":{},\"verdict\":{},\"fingerprint\":{},\"headline\":{}}}",
                dmvk::cert::jstr(input),
                dmvk::cert::jstr(v),
                dmvk::cert::jstr(fp),
                dmvk::cert::jstr(h)
            )
        }).collect();
        println!("[{}]", items.join(","));
    } else {
        println!("{:<52} {:<13} {}", "命题", "结论", "证书指纹");
        println!("{}", "-".repeat(96));
        for (input, v, fp, _) in &rows {
            println!("{:<52} {:<13} {}", truncate(input, 50), v, &fp[..16]);
        }
        println!("{}", "-".repeat(96));
        println!("共 {} 条；肯定结论 {} 条，其余 {} 条（REFUTED/CONDITIONAL/UNKNOWN/INVALID）",
            rows.len(), pass, fail);
    }
    0
}

/// 独立复核证书：重新执行内核，比结论与指纹。
///
/// 注意：这是"同实现重跑"的自洽性检查；
/// 真正的独立内核复核由 Lean 4 完成（见证书中的 lean_source 字段）。
fn cmd_check(path: &str, use_lean: bool) -> i32 {
    let data = match std::fs::read_to_string(path) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("读取证书失败：{}", e);
            return 1;
        }
    };
    let cert = match dmvk::json::parse(&data) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("证书 JSON 非法：{}", e);
            return 1;
        }
    };
    let input = match cert.string("input") {
        Some(v) => v,
        None => {
            eprintln!("证书缺少 input 字段");
            return 1;
        }
    };
    let recorded_kind = cert.string("kind").unwrap_or_default();
    let recorded_fp = cert.string("fingerprint").unwrap_or_default();
    let opts = Options { use_lean, max_points: 4000 };
    let rep = kernel::verify(&input, &opts);
    let actual_fp = rep.cert.fingerprint();

    println!("命题      : {}", input);
    println!("记录结论  : {}", recorded_kind);
    println!("重算结论  : {} / {}", rep.verdict.name(), rep.cert.kind.name());
    println!("记录指纹  : {}", recorded_fp);
    println!("重算指纹  : {}", actual_fp);

    let verdict_ok = recorded_kind == rep.verdict.name() || recorded_kind == rep.cert.kind.name();
    let fp_ok = recorded_fp.is_empty() || recorded_fp == actual_fp;
    if verdict_ok && fp_ok {
        println!("\n✓ 证书自洽：重跑得到相同判定与指纹");
        println!("  注：这是同实现重跑检查；独立内核复核请查看证书中的 Lean 4 字段。");
        0
    } else {
        println!("\n✗ 证书不一致：{}",
            if !verdict_ok { "判定结果不符" } else { "指纹不符（证书内容被修改）" });
        1
    }
}

fn cmd_latex(input: &str, use_lean: bool) -> i32 {
    let opts = Options { use_lean, max_points: 4000 };
    let rep = kernel::verify(input, &opts);
    print!("{}", rep.cert.to_latex());
    0
}

fn parse_expr_input(input: &str) -> Result<dmvk::ast::Expr, String> {
    dmvk::parser::parse(&format!("{} = 0", input))
        .map(|parsed| parsed.claim.lhs)
        .map_err(|e| format!("表达式解析失败：{}", e))
}

fn cmd_integrate(input: &str, var: &str) -> i32 {
    let expr = match parse_expr_input(input) {
        Ok(e) => e,
        Err(e) => { eprintln!("{}", e); return 1; }
    };
    match dmvk::analysis::integrate_certified(&expr, var) {
        Ok(result) => {
            println!("原式: {}", input);
            println!("变量: {}", var);
            println!("原函数: {}", result.antiderivative);
            println!("证书: {}", result.certificate.to_json());
            println!("复核: PASS（导数与原式精确等价）");
            0
        }
        Err(e) => { eprintln!("积分未获支持或复核失败：{}", e); 1 }
    }
}

fn cmd_integrate_check(path: &str) -> i32 {
    let text = match std::fs::read_to_string(path) {
        Ok(v) => v, Err(e) => { eprintln!("读取证书失败：{}", e); return 1; }
    };
    match dmvk::risch::IntegrationCertificate::from_json(&text).and_then(|c| c.verify()) {
        Ok(()) => { println!("积分证书复核通过"); 0 }
        Err(e) => { eprintln!("积分证书无效：{}", e); 1 }
    }
}

fn cmd_sos(input: &str) -> i32 {
    let parsed = match dmvk::parser::parse(input) {
        Ok(v) => v, Err(e) => { eprintln!("命题解析失败：{}", e); return 1; }
    };
    if !parsed.claim.constraints.is_empty() || !matches!(parsed.claim.rel, dmvk::ast::Rel::Ge | dmvk::ast::Rel::Le) {
        eprintln!("SOS 命令只接受无约束的 >= 或 <= 命题"); return 1;
    }
    let lowered = match dmvk::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs) {
        Ok(v) => v, Err(e) => { eprintln!("不能下降到多项式：{}", e); return 1; }
    };
    if !lowered.rules.is_empty() || !lowered.opaque_notes.is_empty()
        || !lowered.lhs.den.as_constant().map(|q| q == dmvk::rational::Rational::one()).unwrap_or(false)
        || !lowered.rhs.den.as_constant().map(|q| q == dmvk::rational::Rational::one()).unwrap_or(false)
    { eprintln!("SOS 只接受普通多项式，不接受有理交叉相乘或不透明函数"); return 1; }
    let diff = match lowered.lhs.num.sub(&lowered.rhs.num) { Ok(v) => v, Err(e) => { eprintln!("多项式减法失败：{}", e); return 1; } };
    let target = if parsed.claim.rel == dmvk::ast::Rel::Ge { diff } else { diff.scale(&dmvk::rational::Rational::from_i64(-1)) };
    match dmvk::sos::prove_nonneg(&target, &lowered.vt) {
        Ok(cert) => {
            println!("状态: CERTIFIED");
            println!("说明: {}", cert.description);
            println!("证书: {}", dmvk::sos::gram_certificate_to_json(&cert));
            0
        }
        Err(e) => { eprintln!("未找到精确 SOS 证书：{}", e); 1 }
    }
}

fn cmd_sos_check(input: &str, path: &str) -> i32 {
    let text = match std::fs::read_to_string(path) {
        Ok(v) => v, Err(e) => { eprintln!("读取 Gram 证书失败：{}", e); return 1; }
    };
    let parsed = match dmvk::parser::parse(input) {
        Ok(v) => v, Err(e) => { eprintln!("命题解析失败：{}", e); return 1; }
    };
    if !parsed.claim.constraints.is_empty() || !matches!(parsed.claim.rel, dmvk::ast::Rel::Ge | dmvk::ast::Rel::Le) {
        eprintln!("SOS 证书只接受无约束的 >= 或 <= 命题"); return 1;
    }
    let lowered = match dmvk::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs) {
        Ok(v) => v, Err(e) => { eprintln!("不能下降到多项式：{}", e); return 1; }
    };
    if !lowered.rules.is_empty() || !lowered.opaque_notes.is_empty()
        || !lowered.lhs.den.as_constant().map(|q| q == dmvk::rational::Rational::one()).unwrap_or(false)
        || !lowered.rhs.den.as_constant().map(|q| q == dmvk::rational::Rational::one()).unwrap_or(false)
    { eprintln!("SOS 只接受普通多项式，不接受有理交叉相乘或不透明函数"); return 1; }
    let diff = match lowered.lhs.num.sub(&lowered.rhs.num) { Ok(v) => v, Err(e) => { eprintln!("多项式减法失败：{}", e); return 1; } };
    let target = if parsed.claim.rel == dmvk::ast::Rel::Ge { diff } else { diff.scale(&dmvk::rational::Rational::from_i64(-1)) };
    match dmvk::sos::verify_gram_json(&target, &lowered.vt, &text) {
        Ok(cert) => { println!("Gram 证书复核通过，基大小 {}", cert.basis.len()); 0 }
        Err(e) => { eprintln!("Gram 证书无效：{}", e); 1 }
    }
}

fn cmd_psatz_check(input: &str, path: &str) -> i32 {
    let text = match std::fs::read_to_string(path) {
        Ok(v) => v, Err(e) => { eprintln!("读取 Positivstellensatz 证书失败：{}", e); return 1; }
    };
    let parsed = match dmvk::parser::parse(input) {
        Ok(v) => v, Err(e) => { eprintln!("命题解析失败：{}", e); return 1; }
    };
    match dmvk::psatz::check_for_claim(&parsed.claim, &text) {
        Ok((prob, cert)) => {
            println!("状态: CERTIFIED");
            println!("说明: {}", cert.description);
            println!("约束计数: {} 个非负乘子源约束, {} 个等式约束; 目标多项式 {} 项", prob.nonneg.len(), prob.eqs.len(), prob.target.terms.len());
            0
        }
        Err(e) => { eprintln!("Positivstellensatz 证书复核失败：{}", e); 1 }
    }
}

fn cmd_psatz_lean(input: &str, path: &str, out_path: &str) -> i32 {
    let text = match std::fs::read_to_string(path) {
        Ok(v) => v, Err(e) => { eprintln!("读取 Positivstellensatz 证书失败：{}", e); return 1; }
    };
    let parsed = match dmvk::parser::parse(input) {
        Ok(v) => v, Err(e) => { eprintln!("命题解析失败：{}", e); return 1; }
    };
    let (prob, cert) = match dmvk::psatz::check_for_claim(&parsed.claim, &text) {
        Ok(v) => v,
        Err(e) => { eprintln!("Positivstellensatz 精确复核未通过，拒绝进入 Lean 导出：{}", e); return 1; }
    };
    match dmvk::psatz::prove_with_lean(&parsed.claim, &prob, &cert) {
        Ok((source, lean_out)) => {
            if !out_path.is_empty() {
                if let Err(e) = std::fs::write(out_path, &source) {
                    eprintln!("Lean 证明通过但写出 .lean 文件失败：{}", e); return 1;
                }
            }
            println!("状态: PROVEN");
            println!("复核: DMVK 精确有理 Positivstellensatz 证书验证 + Lean 4 内核独立验证通过（#print axioms 无 sorryAx）");
            if !out_path.is_empty() { println!("Lean 源码: {}", out_path); }
            println!("Lean 输出: {}", lean_out.trim());
            0
        }
        Err(e) => { eprintln!("Lean 内核独立证明未通过：{}", e); 1 }
    }
}

fn cmd_spec() {
    let c = dmvk::mcp::capabilities_public();
    println!("{}", c);
}

fn truncate(s: &str, n: usize) -> String {
    if s.chars().count() <= n {
        s.to_string()
    } else {
        s.chars().take(n - 1).collect::<String>() + "…"
    }
}

fn cmd_ledger(verify_only: bool) -> i32 {
    let lp = default_ledger();
    if !lp.exists() {
        println!("账本尚不存在：{}", lp.display());
        return 0;
    }
    match Ledger::open(&lp) {
        Err(e) => {
            eprintln!("✗ 审计链校验失败：{}", e);
            1
        }
        Ok(lg) => {
            match lg.verify_chain() {
                Ok(n) => println!("✓ 哈希链完整，共 {} 条记录", n),
                Err(e) => {
                    eprintln!("✗ 哈希链校验失败：{}", e);
                    return 1;
                }
            }
            if !verify_only {
                println!("\n{:<5} {:<22} {:<13} {}", "序号", "时间", "结论", "命题");
                println!("{}", "-".repeat(96));
                for r in lg.records().unwrap_or_default() {
                    println!(
                        "{:<5} {:<22} {:<13} {}",
                        r.seq,
                        r.timestamp,
                        r.verdict,
                        truncate(&r.input, 50)
                    );
                }
                println!("\n链头哈希: {}", lg.head());
            }
            0
        }
    }
}

/// 生成数学命题的推导轨迹（内核真实运算产生）
fn cmd_trace(input: &str, use_lean: bool) -> i32 {
    let trace = match dmvk::algebra_trace::trace_input(input, use_lean) {
        Ok(trace) => trace,
        Err(e) => {
            eprintln!("无法生成轨迹：{}", e);
            return 2;
        }
    };

    // 分开报告结构完整性和数学规则重算，避免把哈希链检查当作证明。
    let (ok, report) = trace.replay_verify();
    let (math_ok, math_report) = trace.verified_replay();

    println!("命题  : {}", input);
    println!("记录判定: {}（此字段不由轨迹哈希链认证）", if trace.verdict.is_empty() { "计算轨迹，无命题裁决" } else { &trace.verdict });
    println!("轨迹  : {} 步（内核真实运算产生）", trace.steps.len());
    println!("完整性: {}", if ok { "✓ 结构与哈希链一致" } else { "✗ 检查失败" });
    println!("数学重放: {}", if math_ok { "✓ 支持的多项式规则已重算" } else { "未通过或此轨迹类型尚不支持" });
    println!("\n--- 推导轨迹 ---");
    for line in &report {
        println!("  {}", line);
    }
    println!("\n--- 数学重放 ---");
    for line in &math_report {
        println!("  {}", line);
    }
    println!("\n--- JSON（可保存后用 dmvk replay 复核）---");
    println!("{}", trace.to_json());
    if ok { 0 } else { 1 }
}

/// 独立复核一个推导轨迹 JSON 的结构和哈希链（不重算数学结论）
fn cmd_replay(path: &str) -> i32 {
    let text = match std::fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("读取失败：{}", e);
            return 2;
        }
    };
    let j = match dmvk::json::parse(&text) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("JSON 解析失败：{}", e);
            return 2;
        }
    };
    let claim = j.string("claim").unwrap_or_default();
    let verdict = j.string("verdict").unwrap_or_default();
    println!("轨迹命题: {}", claim);
    println!("宣称判定: {}", verdict);
    // 逐字段重建 TraceStep（只读取，不信任其 hash）
    let mut steps = Vec::new();
    if let Some(arr) = j.get("steps").and_then(|x| x.as_array()) {
        for item in arr {
            let g = |k: &str| item.string(k).unwrap_or_default();
            let id = match item.get("step_id") {
                Some(dmvk::json::Json::Num(n)) => n.parse::<usize>().unwrap_or(0),
                _ => 0,
            };
            let kind = if g("kind") == "proof" {
                dmvk::prooftrace::TraceKind::Proof
            } else {
                dmvk::prooftrace::TraceKind::Computation
            };
            let parents: Vec<usize> = match item.get("parent_steps").and_then(|x| x.as_array()) {
                Some(arr) => arr.iter().filter_map(|v| match v {
                    dmvk::json::Json::Num(n) => n.parse().ok(),
                    _ => None,
                }).collect(),
                None => Vec::new(),
            };
            let conditions: Vec<String> = match item.get("conditions").and_then(|x| x.as_array()) {
                Some(arr) => arr.iter().filter_map(|v| v.as_str().map(str::to_string)).collect(),
                None => Vec::new(),
            };
            let mut step = dmvk::prooftrace::TraceStep::new(
                id, kind, &g("operation"), &g("input_ast"), &g("output_ast"),
                &g("rule_id"), conditions, &g("certificate"), parents, &g("prev_hash"),
            );
            // 用 JSON 里存的 hash 覆盖，以便 replay 能检测篡改
            step.hash = g("hash");
            steps.push(step);
        }
    }
    let genesis = j.string("genesis").unwrap_or_default();
    let trace = dmvk::prooftrace::Trace { claim, steps, verdict, genesis };
    let (ok, report) = trace.replay_verify();
    let (math_ok, math_report) = trace.verified_replay();
    println!("\n--- 结构与哈希链检查结果 ---");
    for line in &report {
        println!("  {}", line);
    }
    println!("\n结论: {}", if ok { "✓ 结构与哈希链一致（不等同于数学证明或来源认证）" } else { "✗ 结构或哈希链检查失败" });
    println!("数学重放: {}", if math_ok { "✓ 支持的多项式规则已重算" } else { "✗ 未通过或此轨迹类型尚不支持" });
    for line in &math_report {
        println!("  {}", line);
    }
    if ok { 0 } else { 1 }
}

fn usage() {
    println!("DMVK 0.2.0 —— 确定性数学验证内核\n");
    println!("用法:");
    println!("  dmvk verify \"<命题>\" [--no-lean]   验证单个命题并写入审计链");
    println!("  dmvk serve [--port N] [--no-lean]  启动本地界面 (默认 127.0.0.1:8377)");
    println!("  dmvk ledger [--verify-only]        查看 / 校验只追加审计链");
    println!("  dmvk selftest [--no-lean]          运行内置验收测试");
    println!("  dmvk lean                          探测 Lean 4 环境");
    println!("  dmvk mcp                           启动 MCP Server (stdio, JSON-RPC 2.0)");
    println!("  dmvk batch <文件> [--json]         批量验证（每行一条命题）");
    println!("  dmvk spec                          打印能力边界与诚实性规则");
    println!("  dmvk check <证书.json>             独立复核证书（重跑比对判定与指纹）");
    println!("  dmvk latex \"<命题>\"               输出 LaTeX 格式证书");
    println!("  dmvk trace \"<命题>\"               生成内核操作轨迹和哈希链");
    println!("  dmvk trace \"d/dx <多项式>\"        生成可独立重算的求导轨迹");
    println!("  dmvk replay <轨迹.json>            检查轨迹结构、命题链头与哈希链");
    println!(r#"  dmvk integrate "<表达式>" [--var x]  生成并复核受限积分证书"#);
    println!("  dmvk integrate-check <证书.json>   复核积分证书");
    println!(r#"  dmvk sos "<命题>"                  生成精确 SOS Gram 证书"#);
    println!(r#"  dmvk sos-check "<命题>" <证书.json> 复核外部 Gram 证书"#);
    println!(r#"  dmvk psatz-check "<命题>" <证书.json> 复核带约束 Positivstellensatz 多块证书 (psatz-v1)"#);
    println!(r#"  dmvk psatz-lean "<命题>" <证书.json> [--out f.lean] 精确复核后导出并运行 Lean 4 内核证明"#);
    println!("\n命题语法:");
    println!("  [var n : Int] <左式> <关系> <右式> [where <约束>, ...]");
    println!("  关系: = == != < <= > >=");
    println!("  函数: sin cos tan cot sec csc exp ln log log10 sqrt abs");
    println!("        asin acos atan sinh cosh tanh");
    println!("  常数: pi, e");
    println!("\n示例:");
    println!("  dmvk verify \"sin(x)^2 + cos(x)^2 = 1\"");
    println!("  dmvk verify \"(x^2-1)/(x-1) = x+1\"");
    println!("  dmvk verify \"(x^2-1)/(x-1) = x+1 where x != 1\"");
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(|s| s.as_str()).unwrap_or("");
    let use_lean = !args.iter().any(|a| a == "--no-lean");

    let code = match cmd {
        "verify" => {
            let input = args
                .get(2)
                .cloned()
                .or_else(|| {
                    use std::io::Read;
                    let mut s = String::new();
                    std::io::stdin().read_to_string(&mut s).ok().map(|_| s)
                })
                .unwrap_or_default();
            if input.trim().is_empty() {
                eprintln!("缺少命题。用法：dmvk verify \"<命题>\"");
                2
            } else {
                cmd_verify(input.trim(), use_lean);
                0
            }
        }
        "serve" => {
            // 端口优先级：--port > 环境变量 PORT（云平台/容器注入）> 8377。
            let env_port = std::env::var("PORT").ok().and_then(|v| v.parse::<u16>().ok());
            let port = args
                .iter()
                .position(|a| a == "--port")
                .and_then(|i| args.get(i + 1))
                .and_then(|v| v.parse::<u16>().ok())
                .or(env_port)
                .unwrap_or(8377);
            // 云平台容器内需要对外监听；本地默认 DMVK_BIND 仍为 127.0.0.1。
            if std::env::var("DMVK_BIND").is_err() && std::env::var("PORT").is_ok() {
                std::env::set_var("DMVK_BIND", "0.0.0.0");
            }
            let cfg = dmvk::server::Config {
                port,
                ledger_path: default_ledger(),
                ui_path: default_ui(),
                opts: Options { use_lean, max_points: 4000 },
            };
            match dmvk::server::serve(cfg) {
                Ok(_) => 0,
                Err(e) => {
                    eprintln!("启动失败：{}", e);
                    1
                }
            }
        }
        "batch" => {
            let path = args.get(2).cloned().unwrap_or_default();
            if path.is_empty() {
                eprintln!("用法：dmvk batch <文件> [--json] [--no-lean]");
                2
            } else {
                cmd_batch(&path, use_lean, args.iter().any(|a| a == "--json"))
            }
        }
        "spec" => { cmd_spec(); 0 }
        "check" => {
            let path = args.get(2).cloned().unwrap_or_default();
            if path.is_empty() {
                eprintln!("用法：dmvk check <证书.json> [--no-lean]");
                2
            } else {
                cmd_check(&path, use_lean)
            }
        }
        "latex" => {
            let input = args.get(2).cloned().unwrap_or_default();
            if input.trim().is_empty() {
                eprintln!("用法：dmvk latex \"<命题>\"");
                2
            } else {
                cmd_latex(input.trim(), use_lean)
            }
        }
        "ledger" => cmd_ledger(args.iter().any(|a| a == "--verify-only")),
        "trace" => {
            let input = args.get(2).cloned().unwrap_or_default();
            if input.trim().is_empty() {
                eprintln!("用法：dmvk trace \"<命题>\"");
                2
            } else {
                cmd_trace(input.trim(), use_lean)
            }
        }
        "replay" => {
            let path = args.get(2).cloned().unwrap_or_default();
            if path.trim().is_empty() {
                eprintln!("用法：dmvk replay <轨迹.json>");
                2
            } else {
                cmd_replay(path.trim())
            }
        }
        "integrate" => {
            let input = args.get(2).cloned().unwrap_or_default();
            let var = args.iter().position(|a| a == "--var").and_then(|i| args.get(i + 1)).map(String::as_str).unwrap_or("x");
            if input.trim().is_empty() { eprintln!(r#"用法：dmvk integrate "<表达式>" [--var x]"#); 2 } else { cmd_integrate(input.trim(), var) }
        }
        "integrate-check" => {
            let path = args.get(2).cloned().unwrap_or_default();
            if path.is_empty() { eprintln!("用法：dmvk integrate-check <证书.json>"); 2 } else { cmd_integrate_check(path.trim()) }
        }
        "sos" => {
            let input = args.get(2).cloned().unwrap_or_default();
            if input.trim().is_empty() { eprintln!(r#"用法：dmvk sos "<命题>""#); 2 } else { cmd_sos(input.trim()) }
        }
        "sos-check" => {
            let input = args.get(2).cloned().unwrap_or_default();
            let path = args.get(3).cloned().unwrap_or_default();
            if input.trim().is_empty() || path.is_empty() { eprintln!(r#"用法：dmvk sos-check "<命题>" <证书.json>"#); 2 } else { cmd_sos_check(input.trim(), path.trim()) }
        }
        "psatz-check" => {
            let input = args.get(2).cloned().unwrap_or_default();
            let path = args.get(3).cloned().unwrap_or_default();
            if input.trim().is_empty() || path.is_empty() { eprintln!(r#"用法：dmvk psatz-check "<命题>" <证书.json>"#); 2 } else { cmd_psatz_check(input.trim(), path.trim()) }
        }
        "psatz-lean" => {
            let input = args.get(2).cloned().unwrap_or_default();
            let path = args.get(3).cloned().unwrap_or_default();
            let out_path = args.iter().position(|a| a == "--out").and_then(|i| args.get(i + 1)).cloned().unwrap_or_default();
            if input.trim().is_empty() || path.is_empty() { eprintln!(r#"用法：dmvk psatz-lean "<命题>" <证书.json> [--out f.lean]"#); 2 } else { cmd_psatz_lean(input.trim(), path.trim(), out_path.trim()) }
        }
        "selftest" => cmd_selftest(use_lean),
        "lean" => {
            println!("Lean 4: {}", dmvk::lean::probe());
            let mathlib = if dmvk::lean::mathlib_available() {
                "可用（import Mathlib 实际编译通过）"
            } else if dmvk::lean::mathlib_path().is_some() {
                "路径存在，但 import Mathlib 编译未通过；不会启用 Mathlib 策略"
            } else {
                "未配置可加载的 Mathlib 构建目录"
            };
            println!("Mathlib: {}", mathlib);
            0
        }
        "mcp" => match dmvk::mcp::serve_stdio() {
            Ok(_) => 0,
            Err(e) => {
                eprintln!("MCP 服务失败：{}", e);
                1
            }
        },
        "--help" | "-h" | "help" | "" => {
            usage();
            0
        }
        other => {
            eprintln!("未知命令：{}\n", other);
            usage();
            2
        }
    };
    std::process::exit(code);
}
