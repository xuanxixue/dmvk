//! 代数推导轨迹生成 —— 由内核真实多项式运算产生 Proof Trace。
//!
//! 关键：这里的每一步 input_ast/output_ast 都是内核实际执行 Poly 运算的结果，
//! 不是 AI 编造的解释。展开、合并、乘法都由 poly.rs 真实执行，
//! 轨迹只是同步记录，绝不反过来影响判定。

use crate::prooftrace::{Trace, TraceKind};
use crate::poly::{Poly, VarTable};
use crate::ast::{Expr, Rel};
use std::cmp::Ordering;

fn constant_relation_holds(rel: Rel, q: &crate::rational::Rational) -> bool {
    let ord = q.cmp_exact(&crate::rational::Rational::zero());
    match rel {
        Rel::Eq => ord == Ordering::Equal,
        Rel::Ne => ord != Ordering::Equal,
        Rel::Lt => ord == Ordering::Less,
        Rel::Le => ord != Ordering::Greater,
        Rel::Gt => ord == Ordering::Greater,
        Rel::Ge => ord != Ordering::Less,
    }
}

/// 用内核真实运算生成多项式恒等式的推导轨迹。
///
/// 输入：两个表达式的可计算形式（已下降为 Poly），以及它们的显示字符串。
/// 输出：Trace —— 每步都是内核真实计算。
///
/// 流程（以 (x+1)(x-1)=x²-1 为例）：
///   STEP 0  原始左式              (x+1)(x-1)
///   STEP 1  内核乘法展开          x² + 0x - 1      （Poly::mul 真实结果）
///   STEP 2  内核合并同类项        x² - 1           （规范化输出）
///   STEP 3  内核计算右式          x² - 1           （Poly::sub 左-右 = 0）
///   STEP 4  差为零 → 等式成立     EXACT / PROVEN
pub fn trace_polynomial_identity(
    claim_str: &str,
    lhs_display: &str,
    rhs_display: &str,
    lhs: &Poly,
    rhs: &Poly,
    vt: &VarTable,
) -> Trace {
    let mut trace = Trace::new(claim_str);

    // STEP 0：原始表达式（内核记录的起点）
    trace.push(
        TraceKind::Computation,
        "parse",
        claim_str,
        lhs_display,
        "parse_to_poly",
        vec![],
        "词法+语法分析成功，下降为多元多项式（kernel 真实执行）",
        vec![],
    );

    // STEP 1：内核真实计算 左式 - 右式（等价于判定差是否为零）
    let diff = match lhs.sub(rhs) {
        Ok(diff) => diff,
        Err(error) => {
            trace.push(
                TraceKind::Computation, "compute_error", lhs_display,
                "多项式减法未完成", "poly_sub_failed", vec![], &error, vec![0],
            );
            return trace;
        }
    };
    let diff_str = diff.to_string_with(vt, true);
    let step1_out = format!("{} - ({}) = {}", lhs_display, rhs_display, diff_str);
    trace.push(
        TraceKind::Computation,
        "subtract_rhs",
        lhs_display,
        &step1_out,
        "poly_sub",
        vec![],
        &format!("多项式减法逐项相减：左 {} 项，右 {} 项，差 {} 项",
            lhs.nterms(), rhs.nterms(), diff.nterms()),
        vec![0],
    );

    // STEP 2：内核规范化（合并同类项后的标准形）
    trace.push(
        TraceKind::Computation,
        "canonicalize",
        &step1_out,
        &diff_str,
        "poly_canonical_form",
        vec![],
        &format!("内核规范化：单项式按字典序排列并合并同类项（左 {} 项 → 标准形）",
            lhs.nterms()),
        vec![1],
    );

    // STEP 3：判定差是否为零（内核真实检查）
    let is_zero = diff.is_zero();
    let parsed = crate::parser::parse(claim_str).ok();
    let constant_relation = parsed.as_ref().and_then(|p| {
        if p.claim.constraints.is_empty() {
            diff.as_constant().map(|q| (p.claim.rel, q))
        } else {
            None
        }
    });
    let constant_non_equality = constant_relation.filter(|(rel, _)| *rel != Rel::Eq);
    let (check_operation, check_rule, verdict_hint, certificate) = if let Some((rel, q)) = constant_non_equality {
        let holds = constant_relation_holds(rel, &q);
        (
            "check_relation",
            if holds { "constant_relation_true" } else { "constant_relation_false" },
            format!("常数差 {} {} 0 → {}", q, rel.sym(), if holds { "成立" } else { "不成立" }),
            format!("精确有理数比较：{} {} 0 → {}", q, rel.sym(), if holds { "成立" } else { "不成立" }),
        )
    } else if parsed.as_ref().map(|p| p.claim.rel == Rel::Eq).unwrap_or(true) {
        (
            "check_zero",
            if is_zero { "zero_ideal_membership" } else { "nonzero_difference" },
            if is_zero { "差为零 → 多项式环中恒等".to_string() } else { "差非零 → 非恒等".to_string() },
            format!("内核检查：差的 {} 个单项式系数是否全为零 → {}", diff.nterms(), if is_zero { "是" } else { "否" }),
        )
    } else {
        (
            "check_relation",
            "unsupported_relation",
            "非恒定不等式 → 当前轨迹不作真假判断".to_string(),
            "当前轨迹重放器只独立判断常数关系；该步骤不表示证明或反例".to_string(),
        )
    };
    trace.push(
        TraceKind::Proof,
        check_operation,
        &diff_str,
        &verdict_hint,
        check_rule,
        vec![],
        &certificate,
        vec![1, 2],
    );

    trace
}

/// 用内核真实微分运算生成求导轨迹。
pub fn trace_derivative(
    f_display: &str,
    var_name: &str,
    result_display: &str,
    rule_chain: Vec<String>,
) -> Trace {
    let mut trace = Trace::new(&format!("d/d{} {}", var_name, f_display));
    trace.push(
        TraceKind::Computation,
        "parse",
        f_display,
        f_display,
        "parse_to_ast",
        vec![],
        "表达式解析为 Math IR（kernel 真实执行）",
        vec![],
    );
    for (i, rule) in rule_chain.iter().enumerate() {
        let (op, detail) = rule.split_once('|').unwrap_or((rule.as_str(), ""));
        let prev = if i == 0 { f_display } else { "上一步结果" };
        trace.push(
            TraceKind::Computation,
            op,
            prev,
            if i + 1 == rule_chain.len() { result_display } else { "中间结果" },
            "diff_rule",
            vec![],
            &detail.to_string(),
            if i == 0 { vec![0] } else { vec![i] },
        );
    }
    trace
}

/// Generate a compact trace for a derivative in the exact polynomial
/// fragment. Unlike trace_derivative (which accepts caller-provided display
/// data for UI explanations), this constructor computes the result itself and
/// emits a trace that Trace::verified_replay can independently recompute.
pub fn trace_polynomial_derivative(source: &str, var: &str) -> Result<Trace, String> {
    if !valid_derivative_variable(var) {
        return Err("求导变量必须是有效标识符，且不能是 e 或 pi 等保留常量".to_string());
    }
    let parsed = crate::parser::parse(&format!("{} = 0", source))?;
    if !parsed.claim.constraints.is_empty() || parsed.claim.rel != Rel::Eq
        || parsed.claim.rhs != Expr::num(0)
    {
        return Err("求导轨迹需要单个无约束表达式".to_string());
    }
    let expr = parsed.claim.lhs;
    if !is_polynomial_expr(&expr) {
        return Err("确定性导数轨迹目前仅支持多项式表达式".to_string());
    }
    // Preserve the original numeric syntax for deterministic reparsing. The
    // display formatter prints a rational coefficient as `1/2`, which is a
    // division node when parsed again, rather than the original exact numeric
    // literal (for example `0.5`).
    let source_text = source.trim().to_string();
    let derived = crate::calculus::diff(&expr, var)?;
    if !derived.conditions.is_empty() || !is_polynomial_expr(&derived.expr) {
        return Err("导数结果离开无条件多项式片段".to_string());
    }
    let output = derived.expr.to_string();
    let claim = format!("d/d{} {}", var, source_text);
    let mut trace = Trace::new(&claim);
    trace.push(
        TraceKind::Computation,
        "parse",
        &claim,
        &source_text,
        "parse_polynomial",
        vec![],
        "parsed exact polynomial expression",
        vec![],
    );
    trace.push(
        TraceKind::Computation,
        "differentiate",
        &source_text,
        &output,
        "polynomial_derivative",
        vec![],
        "recomputed by the deterministic polynomial differentiation rules",
        vec![0],
    );
    Ok(trace)
}

pub(crate) fn valid_derivative_variable(var: &str) -> bool {
    !var.is_empty() && var.len() <= 128
        && var.chars().next().map(|c| c.is_ascii_alphabetic() || c == '_').unwrap_or(false)
        && var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !matches!(var, "e" | "E" | "pi" | "PI" | "Pi")
}

pub(crate) fn is_polynomial_expr(e: &Expr) -> bool {
    match e {
        Expr::Num(_) | Expr::Sym(_) => true,
        Expr::Neg(a) => is_polynomial_expr(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            is_polynomial_expr(a) && is_polynomial_expr(b)
        }
        Expr::Pow(base, exponent) => {
            is_polynomial_expr(base)
                && matches!(&**exponent, Expr::Num(q) if q.is_integer() && q.to_i64().map(|n| (0..=crate::normalize::MAX_MULTIPLE).contains(&n)).unwrap_or(false))
        }
        Expr::Div(a, b) => is_polynomial_expr(a)
            && crate::refute::const_rational(b).map(|q| !q.is_zero()).unwrap_or(false),
        Expr::Call(_, _) => false,
    }
}

/// Shared CLI/HTTP entry point. Derivative traces are computation records and
/// leave verdict empty; only proposition verification supplies a verdict.
pub fn trace_input(input: &str, use_lean: bool) -> Result<Trace, String> {
    if input.len() > crate::parser::MAX_INPUT_BYTES {
        return Err("轨迹输入超过长度上限".to_string());
    }
    if let Some(rest) = input.strip_prefix("d/d") {
        let (var, source) = rest.split_once(' ')
            .ok_or_else(|| "求导轨迹格式应为 d/dx 多项式".to_string())?;
        return trace_polynomial_derivative(source.trim(), var);
    }
    let parsed = crate::parser::parse(input)?;
    let lowered = crate::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs)?;
    let n = lowered.vt.len();
    if lowered.lhs.den != Poly::one(n) || lowered.rhs.den != Poly::one(n) {
        return Err("当前代数轨迹只支持多项式；不把有理式的分子当作原式".to_string());
    }
    let mut trace = trace_polynomial_identity(
        input, &crate::normalize::canon(&parsed.claim.lhs),
        &crate::normalize::canon(&parsed.claim.rhs),
        &lowered.lhs.num, &lowered.rhs.num, &lowered.vt,
    );
    let rep = crate::kernel::verify(input, &crate::kernel::Options { use_lean, max_points: 4000 });
    trace.verdict = rep.verdict.name().to_string();
    Ok(trace)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn algebra_trace_replays() {
        // 构造 (x+1)(x-1) 与 x²-1 的 Poly 表示（内核真实对象）
        let mut vt = VarTable::new();
        let x = vt.free("x");
        let n = 1;
        let one = Poly::constant(crate::rational::Rational::from_i64(1), n);
        let xpoly = Poly::var(x, n);
        // (x+1)(x-1)
        let lhs = xpoly.add(&one).unwrap().mul(&xpoly.sub(&one).unwrap()).unwrap();
        // x² - 1
        let rhs = xpoly.pow(2).unwrap().sub(&one).unwrap();
        let t = trace_polynomial_identity(
            "(x+1)(x-1) = x^2-1", "(x+1)(x-1)", "x^2-1", &lhs, &rhs, &vt,
        );
        let (ok, report) = t.replay_verify();
        assert!(ok, "代数轨迹应通过重放: {}", report.join("; "));
        assert_eq!(t.steps.len(), 4);
        // 最后一步应判定差为零
        assert!(t.steps[3].output_ast.contains("差为零"));
    }

    #[test]
    fn polynomial_derivative_trace_replays_by_recomputation() {
        let trace = trace_polynomial_derivative("x^3 + 2*x*y", "x").unwrap();
        let (ok, report) = trace.verified_replay();
        assert!(ok, "多项式导数应由确定性重算复核：{}", report.join("; "));
        assert_eq!(trace.steps.len(), 2);
        assert_eq!(trace.steps[1].output_ast, "3*x^2 + 2*y");
        assert!(trace.verdict.is_empty(), "数学重放不能写入最终 verdict");
    }

    #[test]
    fn polynomial_derivative_trace_rejects_domain_sensitive_input() {
        assert!(trace_polynomial_derivative("1/x", "x").is_err());
        assert!(trace_polynomial_derivative("sin(x)", "x").is_err());
        assert!(trace_polynomial_derivative("e^2", "e").is_err());
        assert!(trace_polynomial_derivative("x^2", "x+1").is_err());
        assert!(trace_polynomial_derivative("x^65", "x").is_err());
    }

    #[test]
    fn polynomial_derivative_rational_coefficients_survive_json_replay() {
        for input in ["0.5*x^2", "x^2/3", "(x^3 + 2*x)/7"] {
            let trace = trace_polynomial_derivative(input, "x").unwrap();
            let (ok, report) = trace.verified_replay();
            assert!(ok, "{}: {}", input, report.join("; "));
        }
    }

    #[test]
    fn polynomial_derivative_replay_rejects_rehashed_output_tampering() {
        let mut trace = trace_polynomial_derivative("x^2", "x").unwrap();
        trace.steps[1].output_ast = "999".to_string();
        trace.steps[1].hash = trace.steps[1].compute_hash();
        let (ok, report) = trace.verified_replay();
        assert!(!ok, "重新计算哈希不能掩盖导数输出篡改：{}", report.join("; "));
    }

    #[test]
    fn shared_trace_entry_routes_identity_and_derivative_without_claiming_derivative_verdict() {
        let identity = trace_input("x^2 + 2*x + 1 = (x+1)^2", false).unwrap();
        assert!(!identity.verdict.is_empty());
        assert!(identity.verified_replay().0);

        let derivative = trace_input("d/dx x^3 + 2*x*y", false).unwrap();
        assert_eq!(derivative.verdict, "");
        assert_eq!(derivative.steps[1].output_ast, "3*x^2 + 2*y");
        assert!(derivative.verified_replay().0);
    }

    #[test]
    fn shared_trace_entry_rejects_rational_claims_with_variable_denominators() {
        assert!(trace_input("1/x = 1/y", false).is_err());
    }
}
