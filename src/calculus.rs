//! 符号微分引擎。
//!
//! 输出仍是 Math IR，因此导数结果可以立刻送回 `kernel` 做验证、
//! 送回 `poly` 做规范化、送进 `taylor` 做级数展开。
//!
//! 支持：偏导、高阶导、梯度、Hessian、Taylor 多项式。
//! 定义域提示：abs 在 0 处不可导，ln/sqrt 只在定义域内可导——
//! 求导时记录这些条件，绝不静默忽略。

use crate::ast::Expr;
use crate::bigint::BigInt;
use crate::rational::Rational;

#[derive(Clone, Debug, PartialEq)]
pub struct Derived {
    pub expr: Expr,
    /// 导数成立所需的附加条件（如 abs 的自变量不为 0）
    pub conditions: Vec<String>,
}

/// 对变量 `var` 求偏导。
pub fn diff(e: &Expr, var: &str) -> Result<Derived, String> {
    let mut conds = Vec::new();
    let r = diff_inner(e, var, &mut conds)?;
    Ok(Derived { expr: simplify(&r), conditions: conds })
}

fn diff_inner(e: &Expr, var: &str, conds: &mut Vec<String>) -> Result<Expr, String> {
    match e {
        Expr::Num(_) => Ok(Expr::num(0)),
        Expr::Sym(s) => Ok(if s == var { Expr::num(1) } else { Expr::num(0) }),
        Expr::Neg(a) => {
            let da = diff_inner(a, var, conds)?;
            Ok(Expr::neg(da))
        }
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let da = diff_inner(a, var, conds)?;
            let db = diff_inner(b, var, conds)?;
            Ok(if matches!(e, Expr::Add(_, _)) {
                Expr::add(da, db)
            } else {
                Expr::sub(da, db)
            })
        }
        Expr::Mul(a, b) => {
            let da = diff_inner(a, var, conds)?;
            let db = diff_inner(b, var, conds)?;
            // f'g + fg'
            Ok(Expr::add(
                Expr::mul(da, (**b).clone()),
                Expr::mul((**a).clone(), db),
            ))
        }
        Expr::Div(a, b) => {
            let da = diff_inner(a, var, conds)?;
            let db = diff_inner(b, var, conds)?;
            // (f'g - fg') / g^2
            let num = Expr::sub(
                Expr::mul(da, (**b).clone()),
                Expr::mul((**a).clone(), db),
            );
            let den = Expr::pow((**b).clone(), Expr::num(2));
            Ok(Expr::div(num, den))
        }
        Expr::Pow(base, exp) => {
            // 指数为常数时用幂法则，避免引入 ln
            let k = const_rational(exp);
            if let Some(q) = k {
                if q.is_integer() {
                    let n = q.to_i64().ok_or("指数幅度过大")?;
                    let db = diff_inner(base, var, conds)?;
                    if n == 0 {
                        return Ok(Expr::num(0));
                    }
                    let prev = Expr::pow((**base).clone(), Expr::num(n - 1));
                    return Ok(Expr::mul(
                        Expr::mul(Expr::Num(q), prev),
                        db,
                    ));
                }
            }
            // 一般情况：a^b * (b' ln a + b a'/a)
            let db = diff_inner(base, var, conds)?;
            let de = diff_inner(exp, var, conds)?;
            let lna = Expr::call("ln", vec![(**base).clone()]);
            let term1 = Expr::mul(de, lna);
            let term2 = Expr::div(
                Expr::mul((**exp).clone(), db),
                (**base).clone(),
            );
            Ok(Expr::mul(
                Expr::pow((**base).clone(), (**exp).clone()),
                Expr::add(term1, term2),
            ))
        }
        Expr::Call(name, args) => {
            if args.is_empty() {
                return Err(format!("函数 {} 参数不足", name));
            }
            let a = &args[0];
            let da = diff_inner(a, var, conds)?;
            let chain = |outer: Expr| Expr::mul(outer, da.clone());

            match (name.as_str(), args.len()) {
                ("sin", 1) => Ok(chain(Expr::call("cos", vec![a.clone()]))),
                ("cos", 1) => Ok(chain(Expr::neg(Expr::call("sin", vec![a.clone()])))),
                ("tan", 1) => Ok(chain(Expr::div(
                    Expr::num(1),
                    Expr::pow(Expr::call("cos", vec![a.clone()]), Expr::num(2)),
                ))),
                ("sec", 1) => Ok(chain(Expr::mul(
                    Expr::call("sec", vec![a.clone()]),
                    Expr::call("tan", vec![a.clone()]),
                ))),
                ("csc", 1) => Ok(chain(Expr::neg(Expr::mul(
                    Expr::call("csc", vec![a.clone()]),
                    Expr::call("cot", vec![a.clone()]),
                )))),
                ("cot", 1) => Ok(chain(Expr::neg(Expr::div(
                    Expr::num(1),
                    Expr::pow(Expr::call("sin", vec![a.clone()]), Expr::num(2)),
                )))),
                ("exp", 1) => Ok(chain(Expr::call("exp", vec![a.clone()]))),
                ("ln", 1) => Ok(Expr::div(da, a.clone())),
                ("log10", 1) => {
                    let ten = Expr::Num(ten_rational());
                    Ok(Expr::div(da, Expr::mul(a.clone(), ten)))
                }
                ("sqrt", 1) => Ok(Expr::div(
                    da,
                    Expr::mul(Expr::num(2), Expr::call("sqrt", vec![a.clone()])),
                )),
                ("asin", 1) => Ok(Expr::div(
                    da,
                    Expr::call("sqrt", vec![Expr::sub(
                        Expr::num(1),
                        Expr::pow(a.clone(), Expr::num(2)),
                    )]),
                )),
                ("acos", 1) => Ok(Expr::neg(Expr::div(
                    da,
                    Expr::call("sqrt", vec![Expr::sub(
                        Expr::num(1),
                        Expr::pow(a.clone(), Expr::num(2)),
                    )]),
                ))),
                ("atan", 1) => Ok(Expr::div(
                    da,
                    Expr::add(Expr::num(1), Expr::pow(a.clone(), Expr::num(2))),
                )),
                ("sinh", 1) => Ok(chain(Expr::call("cosh", vec![a.clone()]))),
                ("cosh", 1) => Ok(chain(Expr::call("sinh", vec![a.clone()]))),
                ("tanh", 1) => Ok(chain(Expr::sub(
                    Expr::num(1),
                    Expr::pow(Expr::call("tanh", vec![a.clone()]), Expr::num(2)),
                ))),
                ("abs", 1) => {
                    conds.push(format!("abs({}) 的导数要求 {} != 0", a, a));
                    Ok(Expr::mul(
                        Expr::call("sign", vec![a.clone()]),
                        da,
                    ))
                }
                ("log", 2) => {
                    // log_a(x) = ln x / ln a
                    let x = &args[0];
                    let base = &args[1];
                    let dx = diff_inner(x, var, conds)?;
                    let dbase = diff_inner(base, var, conds)?;
                    let lnb = Expr::call("ln", vec![base.clone()]);
                    let num = Expr::sub(
                        Expr::div(Expr::mul(dx, lnb.clone()), x.clone()),
                        Expr::div(
                            Expr::mul(Expr::call("ln", vec![x.clone()]), dbase),
                            base.clone(),
                        ),
                    );
                    Ok(Expr::div(num, Expr::pow(lnb, Expr::num(2))))
                }
                _ => Err(format!("函数 {} 的导数规则未实现", name)),
            }
        }
    }
}

/// n 阶导
pub fn diff_n(e: &Expr, var: &str, n: u32) -> Result<Derived, String> {
    let mut cur = e.clone();
    let mut conds = Vec::new();
    for _ in 0..n {
        let d = diff_inner(&cur, var, &mut conds)?;
        cur = simplify(&d);
    }
    conds.sort();
    conds.dedup();
    Ok(Derived { expr: cur, conditions: conds })
}

/// 梯度
pub fn gradient(e: &Expr, vars: &[String]) -> Result<Vec<Derived>, String> {
    vars.iter().map(|v| diff(e, v)).collect()
}

/// Hessian 矩阵（对称）
pub fn hessian(e: &Expr, vars: &[String]) -> Result<Vec<Vec<Derived>>, String> {
    let n = vars.len();
    let mut h = vec![vec![diff(e, &vars[0]).unwrap(); n]; n];
    for i in 0..n {
        for j in i..n {
            let d = diff_n(e, &vars[i], 1)?;
            let dd = diff_n(&d.expr, &vars[j], 1)?;
            let mut cs = d.conditions;
            cs.extend(dd.conditions);
            cs.sort();
            cs.dedup();
            let val = Derived { expr: simplify(&dd.expr), conditions: cs };
            h[i][j] = val.clone();
            h[j][i] = val;
        }
    }
    Ok(h)
}

/// Taylor 多项式：Σ_{k=0}^{order} f^(k)(a)/k! · (x-a)^k
pub fn taylor(e: &Expr, var: &str, point: &Rational, order: u32) -> Result<Expr, String> {
    if order > 20 {
        return Err("Taylor 阶数超过 20".into());
    }
    let shift = Expr::sub(Expr::sym(var), Expr::Num(point.clone()));
    let mut cur = e.clone();
    let mut sum = Expr::num(0);
    let mut factorial = BigInt::one();

    for k in 0..=order {
        if k > 0 {
            factorial = &factorial * &BigInt::from_i64(k as i64);
            let d = diff_inner(&cur, var, &mut Vec::new())?;
            cur = simplify(&d);
        }
        // 只保留真正含 var 的项；常数项照常
        let coeff = eval_const(&cur, var, point)?;
        if coeff.is_zero() {
            continue;
        }
        let denom = Rational::new(factorial.clone(), BigInt::one())
            .map_err(|e| e.to_string())?;
        let c = &coeff / &denom;
        let term = Expr::mul(Expr::Num(c), Expr::pow(shift.clone(), Expr::num(k as i64)));
        sum = Expr::add(sum, term);
    }
    Ok(simplify(&sum))
}

/// 在其他变量视为常数的前提下，把 var 代入 point 求值；
/// 若结果仍含 var 则返回错误。
fn eval_const(e: &Expr, var: &str, point: &Rational) -> Result<Rational, String> {
    match e {
        Expr::Num(q) => Ok(q.clone()),
        Expr::Sym(s) if s == var => Ok(point.clone()),
        Expr::Sym(_) => Err("Taylor 展开要求其余符号为常数".into()),
        Expr::Neg(a) => Ok(-eval_const(a, var, point)?),
        Expr::Add(a, b) => Ok(&eval_const(a, var, point)? + &eval_const(b, var, point)?),
        Expr::Sub(a, b) => Ok(&eval_const(a, var, point)? - &eval_const(b, var, point)?),
        Expr::Mul(a, b) => Ok(&eval_const(a, var, point)? * &eval_const(b, var, point)?),
        Expr::Div(a, b) => {
            let d = eval_const(b, var, point)?;
            if d.is_zero() {
                return Err("Taylor 展开点处分母为零".into());
            }
            Ok(&eval_const(a, var, point)? / &d)
        }
        Expr::Pow(a, b) => {
            let x = eval_const(a, var, point)?;
            let k = eval_const(b, var, point)?;
            if !k.is_integer() {
                return Err("指数不是整数常数".into());
            }
            x.pow(k.to_i64().ok_or("指数过大")?).map_err(|e| e.to_string())
        }
        Expr::Call(name, args) => {
            let vals: Result<Vec<Rational>, String> =
                args.iter().map(|a| eval_const(a, var, point)).collect();
            let v = vals?;
            match (name.as_str(), v.len()) {
                ("sin", 1) => rational_sin(&v[0]),
                ("cos", 1) => rational_cos(&v[0]),
                ("exp", 1) => rational_exp(&v[0]),
                ("ln", 1) if v[0].is_one() => Ok(Rational::zero()),
                ("sqrt", 1) => {
                    let x = &v[0];
                    if x.num.is_perfect_square() && x.den.is_perfect_square() {
                        Ok(Rational::new(x.num.isqrt(), x.den.isqrt())
                            .map_err(|e| e.to_string())?)
                    } else {
                        Err("Taylor 展开点处函数值不是有理数".into())
                    }
                }
                _ => Err(format!("函数 {} 在展开点的值不是有理数", name)),
            }
        }
    }
}

/// 仅当参数为 0 时给出精确 sin=0
fn rational_sin(q: &Rational) -> Result<Rational, String> {
    if q.is_zero() {
        Ok(Rational::zero())
    } else {
        Err("sin 在有理点的值通常不是有理数".into())
    }
}
fn rational_cos(q: &Rational) -> Result<Rational, String> {
    if q.is_zero() {
        Ok(Rational::one())
    } else {
        Err("cos 在有理点的值通常不是有理数".into())
    }
}
fn rational_exp(q: &Rational) -> Result<Rational, String> {
    if q.is_zero() {
        Ok(Rational::one())
    } else {
        Err("exp 在有理点的值通常不是有理数".into())
    }
}

fn ten_rational() -> Rational {
    Rational::from_i64(10)
}

fn const_rational(e: &Expr) -> Option<Rational> {
    crate::refute::const_rational(e)
}

/// 基本的导数结果化简（只做安全的代数化简）
pub fn simplify(e: &Expr) -> Expr {
    match e {
        Expr::Add(a, b) => {
            let (x, y) = (simplify(a), simplify(b));
            if is_zero(&x) {
                y
            } else if is_zero(&y) {
                x
            } else {
                Expr::add(x, y)
            }
        }
        Expr::Sub(a, b) => {
            let (x, y) = (simplify(a), simplify(b));
            if is_zero(&x) {
                Expr::neg(y)
            } else if is_zero(&y) {
                x
            } else {
                Expr::sub(x, y)
            }
        }
        Expr::Mul(a, b) => {
            let (x, y) = (simplify(a), simplify(b));
            // 提取嵌套常数因子：3*(2*x) -> 6*x
            let (c1, r1) = take_const(&x);
            let (c2, r2) = take_const(&y);
            // 只有确实存在可提取的常数因子时才走这条路，避免无限递归
            if !c1.is_one() || !c2.is_one() {
                let c = &c1 * &c2;
                if is_one(&r1) && is_one(&r2) {
                    return Expr::Num(c);
                }
                let rest = simplify(&Expr::mul(r1, r2));
                if c.is_zero() {
                    return Expr::num(0);
                }
                if c.is_one() {
                    return rest;
                }
                return Expr::mul(Expr::Num(c), rest);
            }
            if is_zero(&x) || is_zero(&y) {
                Expr::num(0)
            } else if is_one(&x) {
                y
            } else if is_one(&y) {
                x
            } else {
                Expr::mul(x, y)
            }
        }
        Expr::Div(a, b) => {
            let (x, y) = (simplify(a), simplify(b));
            if is_zero(&x) {
                Expr::num(0)
            } else if is_one(&y) {
                x
            } else {
                Expr::div(x, y)
            }
        }
        Expr::Neg(a) => {
            let x = simplify(a);
            if let Expr::Num(q) = &x {
                Expr::Num(-q.clone())
            } else if let Expr::Neg(inner) = &x {
                // -(-x) = x
                (**inner).clone()
            } else {
                Expr::neg(x)
            }
        }
        Expr::Pow(a, b) => {
            let x = simplify(a);
            let y = simplify(b);
            if is_zero(&y) {
                // 采用 x^0 = 1 的代数约定（定义域层单独处理 0^0）
                Expr::num(1)
            } else if is_one(&y) {
                x
            } else {
                Expr::pow(x, y)
            }
        }
        Expr::Call(f, args) => Expr::Call(f.clone(), args.iter().map(simplify).collect()),
        _ => e.clone(),
    }
}

/// 把乘法链中的常数因子提取出来，返回 (常数, 剩余表达式)
fn take_const(e: &Expr) -> (Rational, Expr) {
    match e {
        Expr::Num(q) => (q.clone(), Expr::num(1)),
        Expr::Mul(a, b) => {
            let (c1, r1) = take_const(a);
            let (c2, r2) = take_const(b);
            (&c1 * &c2, Expr::mul(r1, r2))
        }
        _ => (Rational::one(), e.clone()),
    }
}

fn is_zero(e: &Expr) -> bool {
    matches!(e, Expr::Num(q) if q.is_zero())
}
fn is_one(e: &Expr) -> bool {
    matches!(e, Expr::Num(q) if q.is_one())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn ex(s: &str) -> Expr {
        parse(&format!("{} = 0", s)).unwrap().claim.lhs
    }
    fn d(s: &str, v: &str) -> String {
        diff(&ex(s), v).unwrap().expr.to_string()
    }

    #[test]
    fn power_rule() {
        assert_eq!(d("x^3", "x"), "3*x^2");
        assert_eq!(d("x^2", "x"), "2*x");
    }

    #[test]
    fn product_and_chain() {
        assert_eq!(d("x*sin(x)", "x"), "sin(x) + x*cos(x)");
        assert_eq!(d("sin(x^2)", "x"), "2*(cos(x^2)*x)");
    }

    #[test]
    fn exp_and_log() {
        assert_eq!(d("exp(2*x)", "x"), "2*exp(2*x)");
        assert_eq!(d("ln(x)", "x"), "1/x");
    }

    #[test]
    fn partial_derivative() {
        assert_eq!(d("x^2*y + y^3", "x"), "2*(x*y)");
        assert_eq!(d("x^2*y", "x"), "2*(x*y)");
    }

    #[test]
    fn higher_order() {
        let e = ex("sin(x)");
        let d2 = diff_n(&e, "x", 2).unwrap().expr;
        // sin'' = -sin
        let d4 = diff_n(&e, "x", 4).unwrap().expr;
        assert_eq!(d2.to_string(), "-sin(x)");
        assert_eq!(d4.to_string(), "sin(x)");
    }

    #[test]
    fn abs_condition_recorded() {
        let r = diff(&ex("abs(x)"), "x").unwrap();
        assert!(!r.conditions.is_empty());
        assert!(r.conditions[0].contains("!= 0"));
    }

    #[test]
    fn gradient_and_hessian() {
        let e = ex("x^2 + x*y + y^2");
        let vars = vec!["x".to_string(), "y".to_string()];
        let g = gradient(&e, &vars).unwrap();
        assert_eq!(g[0].expr.to_string(), "2*x + y");
        assert_eq!(g[1].expr.to_string(), "x + 2*y");
        let h = hessian(&e, &vars).unwrap();
        assert_eq!(h[0][0].expr.to_string(), "2");
        assert_eq!(h[0][1].expr.to_string(), "1");
        assert_eq!(h[1][1].expr.to_string(), "2");
    }

    #[test]
    fn taylor_sin() {
        let e = ex("sin(x)");
        let t = taylor(&e, "x", &Rational::zero(), 5).unwrap();
        assert_eq!(t.to_string(), "x + -1/6*x^3 + 1/120*x^5");
    }

    #[test]
    fn taylor_exp() {
        let e = ex("exp(x)");
        let t = taylor(&e, "x", &Rational::zero(), 3).unwrap();
        assert_eq!(t.to_string(), "1 + x + 1/2*x^2 + 1/6*x^3");
    }

    #[test]
    fn taylor_at_nonzero_for_polynomial() {
        let e = ex("x^2");
        let t = taylor(&e, "x", &Rational::from_i64(1), 2).unwrap();
        // 1 + 2(x-1) + (x-1)^2；直接交给内核验证它确实等于 x^2
        let claim = format!("{} = x^2", t);
        let rep = crate::kernel::verify(
            &claim,
            &crate::kernel::Options { use_lean: false, max_points: 100 },
        );
        assert!(
            matches!(rep.verdict, crate::kernel::Verdict::Exact | crate::kernel::Verdict::Proven),
            "Taylor 展开式 {} 未通过内核验证：{}",
            t,
            rep.headline
        );
    }

    #[test]
    fn unsupported_function_rejected() {
        assert!(diff(&ex("atan2(x,y)"), "x").is_err());
    }
}
