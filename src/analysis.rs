//! 极限、方程求根、符号积分与有限求和。
//!
//! 所有结果都尽量回到 Math IR，因此可以再送回 `kernel` 用独立方式验证：
//! 例如积分结果可以求导后验证是否等于原式——这不是"相信积分器"，
//! 而是让验证层独立复核。

use crate::ast::Expr;
use crate::calculus;
use crate::bigint::BigInt;
use crate::matrix;
use crate::normalize::Lowerer;
use crate::poly::Poly;
use crate::rational::Rational;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq)]
pub enum LimitResult {
    /// 精确极限值
    Value(Rational),
    /// 极限是无穷（带方向）
    Infinite(bool),
    /// 无法判定
    Unknown(String),
}

/// 求 lim_{var -> point} e。
///
/// 步骤：先直接代入（精确求值）；若为 0/0 型，反复使用洛必达法则
/// （最多 8 次）；若分母趋于零但分子不趋于零，判定为无穷。
pub fn limit(e: &Expr, var: &str, point: &Rational) -> LimitResult {
    let mut cur = e.clone();
    for iteration in 0..8 {
        match crate::refute::eval_exact(&cur, &env_one(var, point)) {
            Ok(v) => return LimitResult::Value(v),
            Err(_) => {}
        }

        // 尝试判断 0/0：把表达式化为有理函数后分别代入
        let mut lw = Lowerer::new();
        let rf = match lw.lower(&cur) {
            Ok(r) => r,
            Err(m) => return LimitResult::Unknown(format!("无法代数下降：{}", m)),
        };
        let nv = poly_eval_at(&rf.num, &lw, var, point);
        let dv = poly_eval_at(&rf.den, &lw, var, point);

        match (nv, dv) {
            (Ok(n), Ok(d)) => {
                if d.is_zero() {
                    if !n.is_zero() {
                        return LimitResult::Infinite(n.is_pos());
                    }
                    // 0/0：洛必达
                    let dn = match calculus::diff(&to_expr(&rf.num, &lw), var) {
                        Ok(x) => x.expr,
                        Err(_) => return LimitResult::Unknown("洛必达求导失败".into()),
                    };
                    let dd = match calculus::diff(&to_expr(&rf.den, &lw), var) {
                        Ok(x) => x.expr,
                        Err(_) => return LimitResult::Unknown("洛必达求导失败".into()),
                    };
                    cur = Expr::div(dn, dd);
                    continue;
                }
                // 分母非零但直接代入失败（通常是超越函数），退回区间
                return match crate::refute::eval_exact(&cur, &env_one(var, point)) {
                    Ok(v) => LimitResult::Value(v),
                    Err(_) => LimitResult::Unknown(format!("第 {} 次迭代仍无法精确求值", iteration)),
                };
            }
            _ => return LimitResult::Unknown("无法在多多项式中定位变量".into()),
        }
    }
    LimitResult::Unknown("洛必达迭代 8 次未收敛".into())
}

fn env_one(var: &str, q: &Rational) -> BTreeMap<String, Rational> {
    let mut m = BTreeMap::new();
    m.insert(var.to_string(), q.clone());
    m
}

/// 在单个变量处精确求值多项式（其他变量视为 0）
fn poly_eval_at(p: &Poly, lw: &Lowerer, var: &str, point: &Rational) -> Result<Rational, String> {
    let mut vid = None;
    for (i, k) in lw.vt.kinds.iter().enumerate() {
        if let crate::poly::VarKind::Free(n) = k {
            if n == var {
                vid = Some(i);
                break;
            }
        }
    }
    let vid = vid.ok_or("变量未出现在多项式中")?;
    let mut acc = Rational::zero();
    for (m, c) in &p.terms {
        if !m.exp.is_zero() {
            return Err("含 exp 累加器，无法按多项式求值".into());
        }
        let mut term = c.clone();
        for (i, &e) in m.vars.iter().enumerate() {
            if e == 0 {
                continue;
            }
            if i == vid {
                term = &term * &point.pow(e as i64).map_err(|x| x.to_string())?;
            } else {
                // 其他变量不为常数，无法在单变量极限中求值
                return Err("表达式含其他自由变量".into());
            }
        }
        acc = &acc + &term;
    }
    Ok(acc)
}

/// 把 Poly 转回 Math IR（用于洛必达求导）
fn to_expr(p: &Poly, lw: &Lowerer) -> Expr {
    let mut sum = Expr::num(0);
    for (m, c) in &p.terms {
        let mut term = Expr::Num(c.clone());
        for (i, &e) in m.vars.iter().enumerate() {
            for _ in 0..e {
                term = Expr::mul(term, Expr::sym(&lw.vt.name(i)));
            }
        }
        if !m.exp.is_zero() {
            term = Expr::mul(term, Expr::call("exp", vec![Expr::sym(&m.exp.to_string_canon())]));
        }
        sum = Expr::add(sum, term);
    }
    sum
}

/// 提取单变量多项式的升幂系数
pub fn polynomial_coeffs(e: &Expr, var: &str) -> Result<Vec<Rational>, String> {
    let mut lw = Lowerer::new();
    let rf = lw.lower(e)?;
    if !rf.den.is_constant() {
        return Err("不是多项式（含变量分母）".into());
    }
    let denominator = rf.den.as_constant().ok_or("多项式分母不是常数")?;
    if denominator.is_zero() {
        return Err("多项式分母恒为零".into());
    }
    let mut vid = None;
    for (i, k) in lw.vt.kinds.iter().enumerate() {
        if let crate::poly::VarKind::Free(n) = k {
            if n == var {
                vid = Some(i);
                break;
            }
        }
    }
    let vid = vid.ok_or("变量未出现")?;
    let mut max_deg = 0usize;
    for m in rf.num.terms.keys() {
        if m.vars[vid] as usize > max_deg {
            max_deg = m.vars[vid] as usize;
        }
    }
    let mut coeffs = vec![Rational::zero(); max_deg + 1];
    for (m, c) in &rf.num.terms {
        if !m.exp.is_zero() {
            return Err("含 exp 累加器，不是普通多项式".into());
        }
        for (i, &e) in m.vars.iter().enumerate() {
            if e > 0 && i != vid {
                return Err("含其他自由变量".into());
            }
        }
        coeffs[m.vars[vid] as usize] = &coeffs[m.vars[vid] as usize] + &(c / &denominator);
    }
    Ok(coeffs)
}

/// 求一元多项式的全部有理根
pub fn solve_polynomial(e: &Expr, var: &str) -> Result<Vec<Rational>, String> {
    let c = polynomial_coeffs(e, var)?;
    let roots = matrix::rational_roots(&c);
    Ok(roots.into_iter().map(|(r, _)| r).collect())
}

/// 符号积分（基本规则）。返回 None 表示不在支持范围内。
pub fn integrate(e: &Expr, var: &str) -> Option<Expr> {
    integrate_basic(e, var).or_else(|| crate::risch::integrate_expr(e, var).ok())
}

fn integrate_basic(e: &Expr, var: &str) -> Option<Expr> {
    match e {
        Expr::Num(_) => Some(Expr::mul(e.clone(), Expr::sym(var))),
        Expr::Sym(s) if s == var => {
            Some(Expr::mul(
                Expr::pow(Expr::sym(var), Expr::num(2)),
                Expr::Num(Rational::new(BigInt::one(), BigInt::from_i64(2)).ok()?),
            ))
        }
        Expr::Sym(_) => Some(Expr::mul(e.clone(), Expr::sym(var))),
        Expr::Mul(a, b) => {
            // 常数因子提出来
            if let Some(k) = crate::refute::const_rational(a) {
                return integrate(b, var).map(|x| Expr::mul(Expr::Num(k), x));
            }
            if let Some(k) = crate::refute::const_rational(b) {
                return integrate(a, var).map(|x| Expr::mul(Expr::Num(k), x));
            }
            None
        }
        Expr::Neg(a) => integrate(a, var).map(Expr::neg),
        Expr::Add(a, b) => {
            let x = integrate(a, var)?;
            let y = integrate(b, var)?;
            Some(Expr::add(x, y))
        }
        Expr::Sub(a, b) => {
            let x = integrate(a, var)?;
            let y = integrate(b, var)?;
            Some(Expr::sub(x, y))
        }
        Expr::Pow(base, exp) => {
            // ∫ x^n dx = x^(n+1)/(n+1)
            if **base == Expr::Sym(var.to_string()) {
                let n = crate::refute::const_rational(exp)?.to_i64()?;
                if n < 0 && n != -1 {
                    let np = n + 1;
                    let den = Expr::Num(Rational::from_i64(np));
                    return Some(Expr::div(
                        Expr::pow(Expr::sym(var), Expr::num(np)),
                        den,
                    ));
                }
                if n == -1 {
                    return Some(Expr::call(
                        "ln",
                        vec![Expr::call("abs", vec![Expr::sym(var)])],
                    ));
                }
                let np = n + 1;
                let den = Rational::new(BigInt::from_i64(np), BigInt::one()).ok()?;
                return Some(Expr::mul(
                    Expr::pow(Expr::sym(var), Expr::num(np)),
                    Expr::Num(den.recip().ok()?),
                ));
            }
            None
        }
        Expr::Call(f, args) if args.len() == 1 => {
            let a = &args[0];
            let affine_arg = if f == "ln" {
                match a {
                    Expr::Call(name, inner) if name == "abs" && inner.len() == 1 => &inner[0],
                    _ => a,
                }
            } else {
                a
            };
            // Integrate elementary functions of an affine argument u = k*x+b.
            // The derivative checker still validates the returned candidate, so
            // this remains a finite exact rule rather than an unverified rewrite.
            let (_offset, slope) = affine_coeffs(affine_arg, var)?;
            if slope.is_zero() {
                return None;
            }
            let inv_slope = slope.recip().ok()?;
            match f.as_str() {
                "sin" => Some(Expr::mul(
                    Expr::Num(inv_slope),
                    Expr::neg(Expr::call("cos", vec![a.clone()])),
                )),
                "cos" => Some(Expr::mul(
                    Expr::Num(inv_slope),
                    Expr::call("sin", vec![a.clone()]),
                )),
                "exp" => Some(Expr::mul(
                    Expr::Num(inv_slope),
                    Expr::call("exp", vec![a.clone()]),
                )),
                "sinh" => Some(Expr::mul(
                    Expr::Num(inv_slope),
                    Expr::call("cosh", vec![a.clone()]),
                )),
                "cosh" => Some(Expr::mul(
                    Expr::Num(inv_slope),
                    Expr::call("sinh", vec![a.clone()]),
                )),
                "ln" => {
                    let abs = Expr::call("abs", vec![affine_arg.clone()]);
                    let primitive = Expr::sub(
                        Expr::mul(affine_arg.clone(), Expr::call("ln", vec![abs])),
                        affine_arg.clone(),
                    );
                    Some(Expr::mul(Expr::Num(inv_slope), primitive))
                }
                _ => None,
            }
        }
        Expr::Div(a, b) => {
            // ∫ 1/x dx
            if **a == Expr::num(1) && **b == Expr::Sym(var.to_string()) {
                return Some(Expr::call(
                    "ln",
                    vec![Expr::call("abs", vec![Expr::sym(var)])],
                ));
            }
            let k = crate::refute::const_rational(b)?;
            if k.is_integer() && !k.is_zero() {
                let inner = integrate(a, var)?;
                return Some(Expr::mul(inner, Expr::Num(k.recip().ok()?)));
            }
            None
        }
        _ => None,
    }
}

/// Return the exact affine coefficients `(offset, slope)` for `offset + slope*var`.
/// Expressions with another free variable, a variable denominator, or degree > 1
/// are rejected so the integration rule cannot silently perform an invalid
/// substitution.
fn affine_coeffs(e: &Expr, var: &str) -> Option<(Rational, Rational)> {
    let coeffs = polynomial_coeffs(e, var).ok()?;
    if coeffs.len() > 2 {
        return None;
    }
    let offset = coeffs.first().cloned().unwrap_or_else(Rational::zero);
    let slope = coeffs.get(1).cloned().unwrap_or_else(Rational::zero);
    Some((offset, slope))
}

/// 有限求和：Σ_{var=from}^{to} expr（区间必须有限且不太大）
pub fn finite_sum(e: &Expr, var: &str, from: i64, to: i64) -> Result<Rational, String> {
    if to < from {
        return Ok(Rational::zero());
    }
    if to - from > 10000 {
        return Err("求和区间超过 10000 项".into());
    }
    let mut acc = Rational::zero();
    for k in from..=to {
        let env = env_one(var, &Rational::from_i64(k));
        let v = crate::refute::eval_exact(e, &env)
            .or_else(|_| {
                // 精确失败时退回区间；只有区间退化为点才接受
                let iv = crate::refute::eval_iv(&e, &env_to_iv(&env))?;
                if iv.lo == iv.hi {
                    crate::interval::f64_to_rational(iv.lo)
                        .ok_or(crate::refute::EvalErr::Unsupported("无法转换".into()))
                } else {
                    Err(crate::refute::EvalErr::Unsupported("区间非退化".into()))
                }
            })
            .map_err(|x| format!("k={} 时无法精确求值：{:?}", k, x))?;
        acc = &acc + &v;
    }
    Ok(acc)
}

fn env_to_iv(env: &BTreeMap<String, Rational>) -> BTreeMap<String, crate::interval::Iv> {
    env.iter()
        .filter_map(|(k, v)| crate::interval::rational_to_iv(v).map(|iv| (k.clone(), iv)))
        .collect()
}

/// 验证积分结果：对结果求导，与原式比较（交给 kernel 判定）
pub fn verify_integral(original: &Expr, var: &str) -> Result<bool, String> {
    let anti = integrate(original, var).ok_or("积分不在支持范围")?;
    Ok(crate::risch::verify_candidate(original, &anti, var).is_ok())
}

/// Return a supported antiderivative with a portable, exactly re-checkable
/// derivative certificate. This covers the basic integration rules and the
/// bounded rational-function subset; it is not a general Risch procedure.
pub fn integrate_certified(e: &Expr, var: &str) -> Result<crate::risch::CertifiedIntegral, String> {
    if var.is_empty() || var.len() > 128
        || !var.chars().next().map(|c| c.is_ascii_alphabetic() || c == '_').unwrap_or(false)
        || !var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err("积分变量名不是受支持的标识符".into());
    }
    let antiderivative = integrate(e, var).ok_or("积分不在支持范围")?;
    let certificate = crate::risch::IntegrationCertificate {
        integrand: e.clone(),
        antiderivative: antiderivative.clone(),
        variable: var.to_string(),
    };
    certificate.verify()?;
    Ok(crate::risch::CertifiedIntegral { antiderivative, certificate })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn ex(s: &str) -> Expr {
        parse(&format!("{} = 0", s)).unwrap().claim.lhs
    }
    fn r(n: i64) -> Rational {
        Rational::from_i64(n)
    }

    #[test]
    fn limit_direct() {
        let e = ex("x^2 + 1");
        assert_eq!(limit(&e, "x", &r(2)), LimitResult::Value(r(5)));
    }

    #[test]
    fn limit_removable_singularity() {
        // (x^2-1)/(x-1) → 2 as x→1
        let e = ex("(x^2-1)/(x-1)");
        assert_eq!(limit(&e, "x", &r(1)), LimitResult::Value(r(2)));
    }

    #[test]
    fn limit_infinite() {
        // 1/x as x→0 → +∞
        let e = ex("1/x");
        assert_eq!(limit(&e, "x", &r(0)), LimitResult::Infinite(true));
    }

    #[test]
    fn polynomial_coeffs_basic() {
        let c = polynomial_coeffs(&ex("2*x^3 - 3*x + 5"), "x").unwrap();
        assert_eq!(c, vec![r(5), r(-3), r(0), r(2)]);
    }

    #[test]
    fn polynomial_coeffs_preserve_constant_denominator() {
        let c = polynomial_coeffs(&ex("(2*x+1)/3"), "x").unwrap();
        assert_eq!(c, vec![Rational::from_dec_str("1/3").unwrap(), Rational::from_dec_str("2/3").unwrap()]);
    }

    #[test]
    fn solve_quadratic() {
        let roots = solve_polynomial(&ex("x^2 - 5*x + 6"), "x").unwrap();
        assert!(roots.contains(&r(2)));
        assert!(roots.contains(&r(3)));
    }

    #[test]
    fn solve_cubic() {
        let roots = solve_polynomial(&ex("x^3 - 6*x^2 + 11*x - 6"), "x").unwrap();
        for v in [1, 2, 3] {
            assert!(roots.contains(&r(v)), "缺少根 {}：{:?}", v, roots);
        }
    }

    #[test]
    fn integrate_polynomial() {
        let f = ex("2*x + 1");
        let anti = integrate(&f, "x").unwrap();
        let d = calculus::diff(&anti, "x").unwrap().expr;
        let rep = crate::kernel::verify(
            &format!("{} = {}", d, f),
            &crate::kernel::Options { use_lean: false, max_points: 100 },
        );
        assert!(matches!(rep.verdict, crate::kernel::Verdict::Exact), "{}", rep.headline);
    }

    #[test]
    fn integrate_trig() {
        assert!(verify_integral(&ex("sin(x)"), "x").unwrap());
        assert!(verify_integral(&ex("cos(x)"), "x").unwrap());
        assert!(verify_integral(&ex("exp(x)"), "x").unwrap());
    }

    #[test]
    fn integrate_affine_elementary_arguments() {
        for input in ["sin(2*x+3)", "cos(3*x-1)", "exp(5*x+2)",
            "sinh(2*x)", "cosh(4*x-7)", "sin(x/2+1/3)", "exp((2*x+1)/3)"] {
            let result = verify_integral(&ex(input), "x");
            match result {
                Ok(true) => {}
                other => panic!("{}: {:?}", input, other),
            }
        }
    }

    #[test]
    fn affine_rule_rejects_nonlinear_argument() {
        assert!(integrate(&ex("sin(x^2)"), "x").is_none());
    }

    #[test]
    fn affine_log_primitive_respects_absolute_value_domain() {
        let anti = integrate(&ex("ln(abs(3*x+1))"), "x").unwrap();
        assert!(anti.to_string().contains("ln(abs(3*x + 1))"), "{}", anti);
        // The candidate and its derivative are defined on precisely the same
        // two components as the integrand: 3*x+1 != 0.
        let certified = integrate_certified(&ex("ln(abs(3*x+1))"), "x").unwrap();
        certified.certificate.verify().unwrap();
    }

    #[test]
    fn integrate_reciprocal() {
        let anti = integrate(&ex("1/x"), "x").unwrap();
        assert_eq!(anti.to_string(), "ln(abs(x))");
        assert!(verify_integral(&ex("1/x"), "x").unwrap());
        // ln|x| is real on both components of the original domain x != 0.
        let abs_x = Expr::call("abs", vec![Expr::sym("x")]);
        assert_eq!(crate::refute::eval_exact(&abs_x, &env_one("x", &r(-1))).unwrap(),
            Rational::from_i64(1));
    }

    #[test]
    fn integrate_repeated_rational_pole() {
        let f = ex("x/(x-1)^2");
        assert!(verify_integral(&f, "x").unwrap());
    }

    #[test]
    fn finite_sum_polynomial() {
        // Σ_{k=1}^{10} k = 55
        let s = finite_sum(&ex("k"), "k", 1, 10).unwrap();
        assert_eq!(s, r(55));
    }

    #[test]
    fn finite_sum_squares() {
        // Σ_{k=1}^{5} k^2 = 55
        let s = finite_sum(&ex("k^2"), "k", 1, 5).unwrap();
        assert_eq!(s, r(55));
    }

    #[test]
    fn finite_sum_empty() {
        assert_eq!(finite_sum(&ex("k"), "k", 5, 1).unwrap(), r(0));
    }
}
