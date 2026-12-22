//! 定义域约束提取。
//!
//! 这是 DMVK 与普通"公式计算器"的根本分界：
//! 判定恒等式时，**约分前后的定义域必须分别记录并比较**。
//!
//! 例如 `(x^2-1)/(x-1)` 与 `x+1` 代数上交叉相乘后差为零，
//! 但左式要求 `x != 1` 而右式没有该限制——系统必须给出 CONDITIONAL 而非 EXACT。

use crate::ast::{Constraint, Expr, Rel};
use crate::normalize::{canon, Lowerer};
use crate::rational::Rational;
use std::collections::BTreeSet;

/// 一条定义域条件。载荷是该表达式的规范化字符串。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Cond {
    /// e ≠ 0
    NonZero(String),
    /// e > 0
    Pos(String),
    /// e ≥ 0
    NonNeg(String),
    /// -1 ≤ e ≤ 1
    InUnit(String),
}

impl Cond {
    pub fn describe(&self) -> String {
        match self {
            Cond::NonZero(s) => format!("{} != 0", s),
            Cond::Pos(s) => format!("{} > 0", s),
            Cond::NonNeg(s) => format!("{} >= 0", s),
            Cond::InUnit(s) => format!("-1 <= {} <= 1", s),
        }
    }
    pub fn expr_key(&self) -> &str {
        match self {
            Cond::NonZero(s) | Cond::Pos(s) | Cond::NonNeg(s) | Cond::InUnit(s) => s,
        }
    }
}

/// 规范化表达式键。
///
/// 优先走多项式下降以获得交换律/系数层面的规范；
/// 下降失败（不支持的函数）时退回语法规范名。
fn norm_key(e: &Expr, negate_ok: bool) -> String {
    let mut lw = Lowerer::new();
    match lw.lower(e) {
        Ok(rf) => {
            let n = rf.num.maxvars();
            let p = rf.num.grow(n);
            if p.is_zero() {
                return "0".to_string();
            }
            p.to_string_with(&lw.vt, negate_ok)
        }
        Err(_) => canon(e),
    }
}

/// 恒真的定义域条件不构成限制，返回 None。
///
/// 例如 `sqrt(2)` 要求的 `2 >= 0` 恒成立，不应让 `sqrt(2)^2 = 2` 降级为 CONDITIONAL。
fn nz(e: &Expr) -> Option<Cond> {
    if let Expr::Call(name, args) = e {
        if name == "abs" && args.len() == 1 {
            return nz(&args[0]);
        }
    }
    if let Some(q) = const_q(e) {
        if !q.is_zero() {
            return None; // 非零常数：恒真
        }
    }
    Some(Cond::NonZero(norm_key(e, true)))
}
fn pos(e: &Expr) -> Option<Cond> {
    if let Some(q) = const_q(e) {
        if q.is_pos() {
            return None;
        }
    }
    Some(Cond::Pos(norm_key(e, false)))
}
fn nonneg(e: &Expr) -> Option<Cond> {
    if let Some(q) = const_q(e) {
        if q.is_nonneg() {
            return None;
        }
    }
    Some(Cond::NonNeg(norm_key(e, false)))
}
fn unit(e: &Expr) -> Option<Cond> {
    if let Some(q) = const_q(e) {
        let one = Rational::one();
        let neg_one = -one.clone();
        if q >= neg_one && q <= one {
            return None;
        }
    }
    Some(Cond::InUnit(norm_key(e, false)))
}

/// 插入条件（None 表示恒真，跳过）
fn put(out: &mut BTreeSet<Cond>, c: Option<Cond>) {
    if let Some(c) = c {
        out.insert(c);
    }
}

fn const_q(e: &Expr) -> Option<Rational> {
    Lowerer::new().const_rational(e)
}

/// 提取表达式成立所需的全部定义域条件。
pub fn domain_of(e: &Expr) -> BTreeSet<Cond> {
    let mut out = BTreeSet::new();
    collect(e, &mut out);
    out
}

fn collect(e: &Expr, out: &mut BTreeSet<Cond>) {
    match e {
        Expr::Num(_) | Expr::Sym(_) => {}

        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
            collect(a, out);
            collect(b, out);
        }

        Expr::Div(a, b) => {
            collect(a, out);
            collect(b, out);
            put(out, nz(b));
        }

        Expr::Neg(a) => collect(a, out),

        Expr::Pow(base, exp) => {
            collect(base, out);
            collect(exp, out);
            match const_q(exp) {
                Some(q) => {
                    if q.is_zero() {
                        // 0^0 无定义
                        put(out, nz(base));
                    } else if q.is_integer() {
                        if q.is_neg() {
                            put(out, nz(base));
                        }
                    } else {
                        // 分数指数 p/q（最简）：q 偶数要求底数非负
                        let den = q.den.to_i64().unwrap_or(1);
                        if den % 2 == 0 {
                            put(out, nonneg(base));
                        }
                        // q 奇数：实数域上奇次根对负数有定义，无额外约束
                    }
                }
                None => {
                    // 符号指数：实数幂要求底数为正
                    put(out, pos(base));
                }
            }
        }

        Expr::Call(name, args) => {
            for a in args {
                collect(a, out);
            }
            match (name.as_str(), args.len()) {
                ("ln", 1) | ("log10", 1) => {
                    if let Expr::Call(inner, values) = &args[0] {
                        if inner == "abs" && values.len() == 1 {
                            // |u| > 0 is exactly u != 0, on both real components.
                            put(out, nz(&values[0]));
                        } else {
                            put(out, pos(&args[0]));
                        }
                    } else {
                        put(out, pos(&args[0]));
                    }
                }
                ("log", 1) => {
                    put(out, pos(&args[0]));
                }
                ("log", 2) => {
                    put(out, pos(&args[0]));
                    put(out, pos(&args[1]));
                    put(out, nz(&Expr::sub(args[1].clone(), Expr::num(1))));
                }
                ("sqrt", 1) => {
                    put(out, nonneg(&args[0]));
                }
                ("tan", 1) | ("sec", 1) => {
                    put(out, nz(&Expr::call("cos", vec![args[0].clone()])));
                }
                ("cot", 1) | ("csc", 1) => {
                    put(out, nz(&Expr::call("sin", vec![args[0].clone()])));
                }
                ("asin", 1) | ("acos", 1) => {
                    put(out, unit(&args[0]));
                }
                _ => {}
            }
        }
    }
}

/// 把用户显式给出的约束翻译成定义域条件集合。
///
/// 只做**直接匹配**层面的蕴含；无法识别的约束不影响判定，
/// 但也不会被用来"消除"定义域条件——这保证了系统不会因为
/// 一条无关约束就错误地放宽定义域。
pub fn conds_from_constraint(c: &Constraint) -> BTreeSet<Cond> {
    let mut out = BTreeSet::new();
    match c.rel {
        Rel::Ne => {
            out.insert(Cond::NonZero(norm_key(
                &Expr::sub(c.lhs.clone(), c.rhs.clone()),
                true,
            )));
        }
        Rel::Gt => {
            let d = Expr::sub(c.lhs.clone(), c.rhs.clone());
            out.insert(Cond::Pos(norm_key(&d, false)));
            out.insert(Cond::NonNeg(norm_key(&d, false)));
        }
        Rel::Ge => {
            let d = Expr::sub(c.lhs.clone(), c.rhs.clone());
            out.insert(Cond::NonNeg(norm_key(&d, false)));
        }
        Rel::Lt => {
            let d = Expr::sub(c.rhs.clone(), c.lhs.clone());
            out.insert(Cond::Pos(norm_key(&d, false)));
            out.insert(Cond::NonNeg(norm_key(&d, false)));
        }
        Rel::Le => {
            let d = Expr::sub(c.rhs.clone(), c.lhs.clone());
            out.insert(Cond::NonNeg(norm_key(&d, false)));
        }
        Rel::Eq => {}
    }
    out
}

pub fn conds_from_constraints(cs: &[Constraint]) -> BTreeSet<Cond> {
    let mut out = BTreeSet::new();
    for c in cs {
        out.extend(conds_from_constraint(c));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn dom(s: &str) -> BTreeSet<Cond> {
        let p = parse(&format!("{} = 0", s)).unwrap();
        domain_of(&p.claim.lhs)
    }

    #[test]
    fn log_absolute_value_requires_only_nonzero_argument() {
        assert_eq!(dom("ln(abs(3*x+1))"), dom("1/(3*x+1)"));
        assert_ne!(dom("ln(3*x+1)"), dom("ln(abs(3*x+1))"));
    }

    fn has(c: &BTreeSet<Cond>, kind: &str) -> bool {
        c.iter().any(|x| match (x, kind) {
            (Cond::NonZero(_), "nz") => true,
            (Cond::Pos(_), "pos") => true,
            (Cond::NonNeg(_), "nn") => true,
            (Cond::InUnit(_), "unit") => true,
            _ => false,
        })
    }

    #[test]
    fn division_nonzero() {
        let d = dom("(x^2-1)/(x-1)");
        assert!(has(&d, "nz"));
    }

    #[test]
    fn log_positive() {
        assert!(has(&dom("ln(x)"), "pos"));
        assert!(has(&dom("log(x,10)"), "pos"));
    }

    #[test]
    fn sqrt_nonneg() {
        assert!(has(&dom("sqrt(x)"), "nn"));
        assert!(has(&dom("x^(1/2)"), "nn"));
        // 奇次根不要求非负
        assert!(!has(&dom("x^(1/3)"), "nn"));
    }

    #[test]
    fn negative_power() {
        assert!(has(&dom("x^(-2)"), "nz"));
        assert!(!has(&dom("x^2"), "nz"));
    }

    #[test]
    fn tan_constraint() {
        assert!(has(&dom("tan(x)"), "nz"));
    }

    #[test]
    fn asin_unit() {
        assert!(has(&dom("asin(x)"), "unit"));
    }

    #[test]
    fn symbolic_exponent_positive_base() {
        // 底数是变量时，实数幂要求底数为正
        assert!(has(&dom("x^y"), "pos"));
        // 底数是正常数时恒真，不构成限制
        assert!(dom("2^x").is_empty());
    }

    #[test]
    fn constraint_cancels_domain() {
        let p = parse("(x^2-1)/(x-1) = x+1 where x != 1").unwrap();
        let d = domain_of(&p.claim.lhs);
        let given = conds_from_constraints(&p.claim.constraints);
        // 约束应当覆盖定义域条件
        assert!(d.is_subset(&given), "d={:?} given={:?}", d, given);
    }

    #[test]
    fn constraint_not_matching() {
        let p = parse("(x^2-1)/(x-1) = x+1 where x != 2").unwrap();
        let d = domain_of(&p.claim.lhs);
        let given = conds_from_constraints(&p.claim.constraints);
        assert!(!d.is_subset(&given));
    }

    #[test]
    fn nonzero_sign_invariant() {
        // x-1 ≠ 0 与 1-x ≠ 0 必须规范化为同一条件
        let a = dom("1/(x-1)");
        let b = dom("1/(1-x)");
        assert_eq!(a, b);
    }

    #[test]
    fn zero_denominator_detected() {
        let d = dom("x/0");
        assert!(has(&d, "nz"));
    }

    #[test]
    fn trivial_conditions_dropped() {
        // 常数条件恒真，不应成为限制
        assert!(dom("sqrt(2)").is_empty(), "{:?}", dom("sqrt(2)"));
        assert!(dom("ln(5)").is_empty());
        assert!(dom("1/3").is_empty());
        assert!(dom("asin(0)").is_empty());
        // 变量条件仍须保留
        assert!(!dom("sqrt(x)").is_empty());
        assert!(!dom("ln(x)").is_empty());
    }
}
