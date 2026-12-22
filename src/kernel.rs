//! 判定层：DMVK 唯一有权产出 Verdict 的模块。
//!
//! 五条不可更改的规则在这里落实：
//!   1. 只读可信内核——本模块不读取任何外部"建议的结论"。
//!   2. 无 AI 依赖——全流程不调用任何模型。
//!   3. 封闭执行——输入只有字符串，输出只有 Verdict + 证书。
//!   4. 独立复核——Lean 通过时升级为 PROVEN；反例可交由 Lean 复核。
//!   5. 可审计——每一步都写进证书的步骤链。
//!
//! 关键诚实性原则：
//!   - 找不到反例**不等于**命题成立 → UNKNOWN。
//!   - 代数上相等但定义域不同 → CONDITIONAL，绝不报 EXACT。
//!   - 任何资源上限触发 → UNKNOWN，绝不猜测。

use crate::ast::{Claim, Ctx, Rel};
use crate::cert::{Cert, CertKind, Counterexample, RuleCert};
use crate::domain::{conds_from_constraints, domain_of, Cond};
use crate::lean;
use crate::normalize::lower_claim;
use crate::parser;
use crate::rational::Rational;
use crate::refute;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// 已获得可检查的形式化证明（Lean 4 内核通过）
    Proven,
    /// 精确运算结果成立
    Exact,
    /// 已获得严格误差界或数值证书
    Certified,
    /// 已获得有效反例
    Refuted,
    /// 仅在指定条件下成立
    Conditional,
    /// 当前方法无法判断
    Unknown,
    /// 数学表达式或类型不合法
    Invalid,
}

impl Verdict {
    pub fn name(&self) -> &'static str {
        match self {
            Verdict::Proven => "PROVEN",
            Verdict::Exact => "EXACT",
            Verdict::Certified => "CERTIFIED",
            Verdict::Refuted => "REFUTED",
            Verdict::Conditional => "CONDITIONAL",
            Verdict::Unknown => "UNKNOWN",
            Verdict::Invalid => "INVALID",
        }
    }
    pub fn is_positive(&self) -> bool {
        matches!(self, Verdict::Proven | Verdict::Exact | Verdict::Certified)
    }
}

#[derive(Clone, Debug)]
pub struct Options {
    /// 是否调用 Lean 4 做独立复核
    pub use_lean: bool,
    /// 反例搜索的最大点数
    pub max_points: usize,
}

impl Default for Options {
    fn default() -> Self {
        Options { use_lean: true, max_points: 4000 }
    }
}

pub struct Report {
    pub verdict: Verdict,
    pub headline: String,
    pub cert: Cert,
}

/// DMVK 主入口：输入一个命题字符串，输出结论与证书。
pub fn verify(input: &str, opts: &Options) -> Report {
    let parsed = match parser::parse(input) {
        Ok(p) => p,
        Err(e) => {
            return Report {
                verdict: Verdict::Invalid,
                headline: format!("输入非法：{}", e),
                cert: empty_cert(input, CertKind::Inconclusive, &e),
            }
        }
    };
    verify_claim(input, &parsed.claim, &parsed.ctx, opts)
}

fn empty_cert(input: &str, kind: CertKind, conclusion: &str) -> Cert {
    Cert {
        kind,
        input: input.to_string(),
        claim: String::new(),
        vars: vec![],
        rules: vec![],
        steps: vec![],
        domain: vec![],
        counterexample: None,
        interval: None,
        lean_source: None,
        lean_output: None,
        conclusion: conclusion.to_string(),
    }
}

fn verify_claim(input: &str, claim: &Claim, ctx: &Ctx, opts: &Options) -> Report {
    let mut steps: Vec<String> = Vec::new();
    steps.push(format!("parse: {}", claim));

    // 收集定义域
    let dom_l = domain_of(&claim.lhs);
    let dom_r = domain_of(&claim.rhs);
    let given = conds_from_constraints(&claim.constraints);
    let miss_l: BTreeSet<Cond> = dom_l.difference(&given).cloned().collect();
    let miss_r: BTreeSet<Cond> = dom_r.difference(&given).cloned().collect();

    let dom_desc: Vec<String> = dom_l
        .union(&dom_r)
        .map(|c| c.describe())
        .collect();
    steps.push(format!(
        "domain: lhs 需 {} 条, rhs 需 {} 条, 约束已覆盖 {} 条",
        dom_l.len(),
        dom_r.len(),
        given.len()
    ));

    // 代数下降
    let lowered = lower_claim(&claim.lhs, &claim.rhs);
    let (verdict, kind, conclusion, counterexample, interval, extra_steps) = match &lowered {
        Err(msg) => {
            steps.push(format!("lower: 失败 —— {}", msg));
            // 代数不可处理：只能靠反例
            match search_with_adaptive(claim, ctx, opts.max_points) {
                Ok(Some(f)) => {
                    let ce = to_ce(&f);
                    (
                        Verdict::Refuted,
                        CertKind::Counterexample,
                        format!("代数下降失败，但在赋值处严格违反命题"),
                        Some(ce),
                        None,
                        vec![format!("refute: 找到反例 {}", fmt_asg(&f.assignment))],
                    )
                }
                Ok(None) => (
                    Verdict::Unknown,
                    CertKind::Inconclusive,
                    format!("代数下降失败（{}），且未找到反例；不能据此断言命题成立", msg),
                    None,
                    None,
                    vec!["refute: 搜索范围内无违反点（这不是证明）".to_string()],
                ),
                Err(e) => (
                    Verdict::Unknown,
                    CertKind::Inconclusive,
                    format!("代数下降失败（{}），反例搜索不可用（{}）", msg, e),
                    None,
                    None,
                    vec![],
                ),
            }
        }
        Ok(lo) => {
            steps.push(format!(
                "lower: {} 个代数变量, {} 条重写规则",
                lo.vt.len(),
                lo.rules.len()
            ));
            if !lo.opaque_notes.is_empty() {
                for n in &lo.opaque_notes {
                    steps.push(format!("note: {}", n));
                }
            }

            // 交叉相乘：lhs.num * rhs.den - rhs.num * lhs.den
            let cross = lo.lhs.num.mul(&lo.rhs.den).and_then(|a| {
                lo.rhs.num.mul(&lo.lhs.den).and_then(|b| a.sub(&b))
            });
            match cross {
                Err(e) => (
                    Verdict::Unknown,
                    CertKind::Inconclusive,
                    format!("交叉相乘超出规模上限：{}", e),
                    None,
                    None,
                    vec![],
                ),
                Ok(d) => {
                    let d = d.grow(lo.vt.len());
                    match d.reduce_all(&lo.rules) {
                        Err(e) => (
                            Verdict::Unknown,
                            CertKind::Inconclusive,
                            format!("代数约化未收敛：{}", e),
                            None,
                            None,
                            vec![],
                        ),
                        Ok(dr) => {
                            steps.push(format!(
                                "cross-multiply then reduce: {} 项 → {}",
                                d.nterms(),
                                dr.nterms()
                            ));
                            // SOS只接收未经有理交叉相乘或不透明重写的普通多项式。
                            // 这样证书中的非负多项式就是命题两边的真实差。
                            let sos_vt = if lo.rules.is_empty()
                                && lo.opaque_notes.is_empty()
                                && lo.lhs.den.as_constant().map(|q| q == Rational::one()).unwrap_or(false)
                                && lo.rhs.den.as_constant().map(|q| q == Rational::one()).unwrap_or(false)
                            {
                                Some(&lo.vt)
                            } else {
                                None
                            };
                            decide_algebraic(
                                claim, ctx, opts, &dr, sos_vt, &miss_l, &miss_r, &mut steps,
                            )
                        }
                    }
                }
            }
        }
    };

    steps.extend(extra_steps);

    // Lean 独立复核
    let mut lean_src = None;
    let mut lean_out = None;
    let mut final_verdict = verdict;
    if opts.use_lean {
        match verdict {
            Verdict::Exact => {
                let r = lean::prove(claim, ctx);
                lean_src = Some(r.source.clone());
                lean_out = Some(r.output.clone());
                if r.ok {
                    steps.push(format!("lean: 内核通过，策略 {}", r.tactic));
                    final_verdict = Verdict::Proven;
                } else {
                    steps.push(format!("lean: 未通过 —— {}", r.reason));
                }
            }
            Verdict::Refuted => {
                if let Some(ce) = &counterexample {
                    let asg: Vec<(String, Rational)> = ce
                        .assignment
                        .iter()
                        .filter_map(|(k, v)| {
                            crate::rational::Rational::from_dec_str(v).map(|q| (k.clone(), q))
                        })
                        .collect();
                    if asg.len() == ce.assignment.len() {
                        let r = lean::check_counterexample(claim, ctx, &asg);
                        lean_src = Some(r.source.clone());
                        lean_out = Some(r.output.clone());
                        steps.push(if r.ok {
                            format!("lean: 反例经内核独立确认，策略 {}", r.tactic)
                        } else {
                            format!("lean: 反例未获内核确认 —— {}", r.reason)
                        });
                    }
                }
            }
            _ => {}
        }
    }

    let headline = match final_verdict {
        Verdict::Proven => format!("Lean 4 内核已独立检查通过：{}", conclusion),
        _ => conclusion.clone(),
    };

    // 证书
    let mut cert = Cert {
        kind,
        input: input.to_string(),
        claim: claim.to_string(),
        vars: vec![],
        rules: vec![],
        steps,
        domain: dom_desc,
        counterexample,
        interval,
        lean_source: lean_src,
        lean_output: lean_out,
        conclusion: headline.clone(),
    };
    if let Ok(lo) = &lowered {
        cert.vars = (0..lo.vt.len()).map(|i| lo.vt.name(i)).collect();
        cert.rules = lo
            .rules
            .iter()
            .map(|r| RuleCert {
                var: lo.vt.name(r.var),
                power: r.power,
                replacement: r.repl.to_string_with(&lo.vt, false),
            })
            .collect();
    }

    Report { verdict: final_verdict, headline, cert }
}

/// 在代数差已知的前提下判定
fn decide_algebraic(
    claim: &Claim,
    ctx: &Ctx,
    opts: &Options,
    dr: &crate::poly::Poly,
    sos_vt: Option<&crate::poly::VarTable>,
    miss_l: &BTreeSet<Cond>,
    miss_r: &BTreeSet<Cond>,
    steps: &mut Vec<String>,
) -> (
    Verdict,
    CertKind,
    String,
    Option<Counterexample>,
    Option<(String, String)>,
    Vec<String>,
) {
    // 差是否为常数
    let as_const = dr.as_constant();

    match claim.rel {
        Rel::Eq => {
            if dr.is_zero() {
                // 代数恒等。定义域必须两侧一致。
                if miss_l == miss_r {
                    steps.push("domain: 两侧定义域一致".to_string());
                    (
                        Verdict::Exact,
                        CertKind::AlgebraicIdentity,
                        "差在多项式环中约化为零，且两侧定义域一致".to_string(),
                        None,
                        None,
                        vec![],
                    )
                } else {
                    let sym: Vec<String> = miss_l
                        .symmetric_difference(miss_r)
                        .map(|c| c.describe())
                        .collect();
                    steps.push(format!("domain: 两侧定义域不一致，附加条件 {}", sym.join("; ")));
                    (
                        Verdict::Conditional,
                        CertKind::DomainConditional,
                        format!(
                            "代数上恒等，但两侧定义域不同；仅在补充条件 [{}] 下成立",
                            sym.join("; ")
                        ),
                        None,
                        None,
                        vec![],
                    )
                }
            } else {
                // 差非零：找反例
                try_refute(claim, ctx, opts, steps, "差约化后非零多项式")
            }
        }

        Rel::Ne => {
            if dr.is_zero() {
                // 恒等于零，与 Ne 矛盾
                match search_with_adaptive(claim, ctx, opts.max_points) {
                    Ok(Some(f)) => {
                        let ce = to_ce(&f);
                        (
                            Verdict::Refuted,
                            CertKind::Counterexample,
                            "差恒为零，命题不成立".to_string(),
                            Some(ce),
                            None,
                            vec!["refute: 差恒为零，任意定义域内的点都是反例".to_string()],
                        )
                    }
                    _ => (
                        Verdict::Unknown,
                        CertKind::Inconclusive,
                        "差恒为零，命题不成立；但未能给出定义域内的具体反例点".to_string(),
                        None,
                        None,
                        vec![],
                    ),
                }
            } else if let Some(c) = as_const {
                if !c.is_zero() {
                    (
                        Verdict::Exact,
                        CertKind::AlgebraicIdentity,
                        format!("差为非零常数 {}，恒不等于零", c),
                        None,
                        None,
                        vec![],
                    )
                } else {
                    (
                        Verdict::Unknown,
                        CertKind::Inconclusive,
                        "差为零".to_string(),
                        None,
                        None,
                        vec![],
                    )
                }
            } else {
                try_refute(claim, ctx, opts, steps, "差依赖变量")
            }
        }

        Rel::Lt | Rel::Le | Rel::Gt | Rel::Ge => {
            // SOS给出的是非严格的全局下界，只用于 >= / <=。
            // 严格不等式需要另有正下界，不能仅凭平方和证明。
            if matches!(claim.rel, Rel::Ge | Rel::Le) {
                if let Some(vt) = sos_vt {
                    let target = if claim.rel == Rel::Ge {
                        dr.clone()
                    } else {
                        dr.scale(&Rational::from_i64(-1))
                    };
                    if let Ok(proof) = crate::sos::prove_nonneg(&target, vt) {
                        let detail = format!(
                            "SOS精确证书：{}×{} 精确 Gram 矩阵；{}",
                            proof.gram.len(), proof.gram.len(), proof.description
                        );
                        steps.push(detail.clone());
                        return (
                            Verdict::Certified,
                            CertKind::SumOfSquares,
                            format!("不等式由精确平方和证书证明：{}", proof.description),
                            None,
                            None,
                            vec![],
                        );
                    }
                }
            }
            if let Some(c) = as_const {
                let sgn = if c.is_zero() {
                    0i8
                } else if c.is_neg() {
                    -1
                } else {
                    1
                };
                let holds = match claim.rel {
                    Rel::Lt => sgn < 0,
                    Rel::Le => sgn <= 0,
                    Rel::Gt => sgn > 0,
                    Rel::Ge => sgn >= 0,
                    _ => false,
                };
                if holds {
                    (
                        Verdict::Exact,
                        CertKind::AlgebraicIdentity,
                        format!("差为常数 {}，不等式恒成立", c),
                        None,
                        None,
                        vec![],
                    )
                } else {
                    match search_with_adaptive(claim, ctx, opts.max_points) {
                        Ok(Some(f)) => {
                            let ce = to_ce(&f);
                            (
                                Verdict::Refuted,
                                CertKind::Counterexample,
                                format!("差为常数 {}，不等式不成立", c),
                                Some(ce),
                                None,
                                vec![],
                            )
                        }
                        _ => (
                            Verdict::Unknown,
                            CertKind::Inconclusive,
                            format!("差为常数 {}，不等式不成立，但未能给出定义域内的反例点", c),
                            None,
                            None,
                            vec![],
                        ),
                    }
                }
            } else {
                try_refute(claim, ctx, opts, steps, "差依赖变量，不等式无法代数证明")
            }
        }
    }
}

fn try_refute(
    claim: &Claim,
    ctx: &Ctx,
    opts: &Options,
    _steps: &mut Vec<String>,
    why: &str,
) -> (
    Verdict,
    CertKind,
    String,
    Option<Counterexample>,
    Option<(String, String)>,
    Vec<String>,
) {
    match search_with_adaptive(claim, ctx, opts.max_points) {
        Ok(Some(f)) => {
            let ce = to_ce(&f);
            let extra = vec![format!(
                "refute: {}；在 {} 处差区间 [{}, {}] 严格不含零",
                why,
                fmt_asg(&f.assignment),
                f.diff.lo,
                f.diff.hi
            )];
            (
                Verdict::Refuted,
                CertKind::Counterexample,
                format!("找到严格反例：{}", fmt_asg(&f.assignment)),
                Some(ce),
                Some((f.diff.lo.to_string(), f.diff.hi.to_string())),
                extra,
            )
        }
        Ok(None) => (
            Verdict::Unknown,
            CertKind::Inconclusive,
            format!(
                "{}；在 {} 个候选点内未找到反例，但未找到反例不等于证明成立",
                why, opts.max_points
            ),
            None,
            None,
            vec![],
        ),
        Err(e) => (
            Verdict::Unknown,
            CertKind::Inconclusive,
            format!("{}；反例搜索不可用：{}", why, e),
            None,
            None,
            vec![],
        ),
    }
}

/// 先运行确定性区间分支定界；未找到具体见证或不适用时，回退到现有有理网格搜索。
/// 只有两种搜索都找不到时才返回 None，调用方仍将其视为 UNKNOWN。
fn search_with_adaptive(
    claim: &Claim,
    ctx: &Ctx,
    max_points: usize,
) -> Result<Option<refute::Found>, String> {
    if let Ok(Some(found)) = refute::search_counterexample_adaptive(claim, ctx, max_points) {
        return Ok(Some(found));
    }
    refute::search_violation(claim, ctx, max_points)
}

fn fmt_asg(a: &[(String, Rational)]) -> String {
    a.iter()
        .map(|(k, v)| format!("{}={}", k, v))
        .collect::<Vec<_>>()
        .join(", ")
}

fn to_ce(f: &refute::Found) -> Counterexample {
    Counterexample {
        assignment: f
            .assignment
            .iter()
            .map(|(k, v)| (k.clone(), v.to_string()))
            .collect(),
        lhs_interval: (f.lhs.lo.to_string(), f.lhs.hi.to_string()),
        rhs_interval: (f.rhs.lo.to_string(), f.rhs.hi.to_string()),
        diff_interval: (f.diff.lo.to_string(), f.diff.hi.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(s: &str) -> Report {
        verify(s, &Options { use_lean: false, max_points: 2000 })
    }

    #[test]
    fn pythagorean_exact() {
        let r = v("sin(x)^2 + cos(x)^2 = 1");
        assert_eq!(r.verdict, Verdict::Exact, "{}", r.headline);
    }

    #[test]
    fn double_angle_exact() {
        assert_eq!(v("sin(2*x) = 2*sin(x)*cos(x)").verdict, Verdict::Exact);
    }

    #[test]
    fn angle_sum_exact() {
        assert_eq!(
            v("sin(x+y) = sin(x)*cos(y) + cos(x)*sin(y)").verdict,
            Verdict::Exact
        );
    }

    #[test]
    fn domain_trap_is_conditional() {
        // 核心验收：约分后相等，但原式在 x=1 无定义
        let r = v("(x^2-1)/(x-1) = x+1");
        assert_eq!(r.verdict, Verdict::Conditional, "{}", r.headline);
        assert!(r.headline.contains("x - 1 != 0") || r.headline.contains("!= 0"), "{}", r.headline);
    }

    #[test]
    fn domain_trap_resolved_by_constraint() {
        let r = v("(x^2-1)/(x-1) = x+1 where x != 1");
        assert_eq!(r.verdict, Verdict::Exact, "{}", r.headline);
    }

    #[test]
    fn false_identity_refuted() {
        let r = v("sin(x)^2 + cos(x)^2 = 2");
        assert_eq!(r.verdict, Verdict::Refuted, "{}", r.headline);
        assert!(r.cert.counterexample.is_some());
    }

    #[test]
    fn false_polynomial_refuted() {
        let r = v("x^2 = x");
        assert_eq!(r.verdict, Verdict::Refuted);
    }

    #[test]
    fn refuted_carries_witness() {
        let r = v("x + 1 = x");
        assert_eq!(r.verdict, Verdict::Refuted);
        let ce = r.cert.counterexample.unwrap();
        assert!(!ce.assignment.is_empty());
        // 差区间必须严格不含零
        let lo: f64 = ce.diff_interval.0.parse().unwrap();
        let hi: f64 = ce.diff_interval.1.parse().unwrap();
        assert!(lo > 0.0 || hi < 0.0, "差区间跨越零： [{}, {}]", lo, hi);
    }

    #[test]
    fn sqrt_identity_exact() {
        assert_eq!(v("sqrt(x)^2 = x").verdict, Verdict::Conditional);
        assert_eq!(v("sqrt(2)^2 = 2").verdict, Verdict::Exact);
    }

    #[test]
    fn exp_identity_exact() {
        assert_eq!(v("exp(x)*exp(-x) = 1").verdict, Verdict::Exact);
    }

    #[test]
    fn inequality_constant() {
        assert_eq!(v("x^2 + 1 > 0").verdict, Verdict::Unknown);
        assert_eq!(v("1 < 2").verdict, Verdict::Exact);
        assert_eq!(v("2 < 1").verdict, Verdict::Refuted);
    }

    #[test]
    fn sos_proves_nonnegative_polynomial_inequality() {
        let r = v("x^2 + 1 >= 0");
        assert_eq!(r.verdict, Verdict::Certified, "{}", r.headline);
        assert_eq!(r.cert.kind, CertKind::SumOfSquares);
        assert!(r.cert.steps.iter().any(|s| s.contains("SOS精确证书")));
    }

    #[test]
    fn sos_proves_multivariate_square_inequality() {
        let r = v("x^2 + 2*x*y + y^2 >= 0");
        assert_eq!(r.verdict, Verdict::Certified, "{}", r.headline);
        assert_eq!(r.cert.kind, CertKind::SumOfSquares);
    }

    #[test]
    fn sos_does_not_prove_strict_inequality_without_positive_bound() {
        let r = v("x^2 > 0");
        assert_eq!(r.verdict, Verdict::Refuted, "{}", r.headline);
    }

    #[test]
    fn invalid_input() {
        assert_eq!(v("x = ").verdict, Verdict::Invalid);
        assert_eq!(v("frobnicate(x) = 1").verdict, Verdict::Invalid);
        assert_eq!(v("x @ y = 1").verdict, Verdict::Invalid);
    }

    #[test]
    fn unknown_is_not_proven() {
        // 无法代数处理且找不到反例 → 必须 UNKNOWN，不能是 EXACT
        let r = v("asin(x) + acos(x) = pi/2");
        assert!(
            matches!(r.verdict, Verdict::Unknown | Verdict::Refuted),
            "不应给出肯定结论，实际 {:?}",
            r.verdict
        );
        assert_ne!(r.verdict, Verdict::Exact);
        assert_ne!(r.verdict, Verdict::Proven);
    }

    #[test]
    fn division_by_zero_invalid_or_unknown() {
        let r = v("1/0 = 1");
        assert!(
            matches!(r.verdict, Verdict::Unknown | Verdict::Invalid | Verdict::Refuted),
            "{:?}",
            r.verdict
        );
        assert_ne!(r.verdict, Verdict::Exact);
    }

    #[test]
    fn certificate_has_steps() {
        let r = v("sin(x)^2 + cos(x)^2 = 1");
        assert!(!r.cert.steps.is_empty());
        assert!(!r.cert.vars.is_empty());
        assert!(!r.cert.rules.is_empty());
    }

    #[test]
    fn certificate_fingerprint_stable() {
        let a = v("x + 0 = x");
        let b = v("x + 0 = x");
        assert_eq!(a.cert.fingerprint(), b.cert.fingerprint());
    }

    #[test]
    fn opaque_functions_never_silently_proven() {
        // 对无法代数处理的函数，非平凡命题绝不能给出肯定结论
        for s in [
            "atan(x) + atan(1/x) = pi/2",
            "asin(x) = acos(x)",
            "atan(x) = atan(x) + 1",
        ] {
            let r = v(s);
            assert!(
                !matches!(r.verdict, Verdict::Exact | Verdict::Proven),
                "{} 不应被肯定，实际 {:?}",
                s,
                r.verdict
            );
        }
    }

    #[test]
    fn abs_counterexample_found() {
        // abs 支持区间求值，x=-1 应构成严格反例
        let r = v("abs(x) = x");
        assert_eq!(r.verdict, Verdict::Refuted, "{}", r.headline);
    }

    #[test]
    fn constraint_cannot_widen_domain() {
        // 无关约束不能消除定义域限制
        let r = v("(x^2-1)/(x-1) = x+1 where y > 0");
        assert_eq!(r.verdict, Verdict::Conditional);
    }

    #[test]
    fn log_domain() {
        let r = v("ln(x) - ln(x) = 0");
        // 代数上 ln(x) 是不定元，差为 0；但左式定义域要求 x>0，右式不要求
        assert_eq!(r.verdict, Verdict::Conditional, "{}", r.headline);
    }

    #[test]
    fn log_domain_resolved_by_constraint() {
        let r = v("ln(x) - ln(x) = 0 where x > 0");
        assert_eq!(r.verdict, Verdict::Exact, "{}", r.headline);
    }
}
