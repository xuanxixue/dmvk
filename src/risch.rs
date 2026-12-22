//! Exact integration for a bounded subset of univariate rational functions.
//!
//! This module is not a general Risch algorithm. It integrates polynomial
//! quotients whose proper-fraction denominator factors completely over the
//! rationals into linear factors (including repeated poles), plus a narrow
//! irreducible-quadratic case. Every returned candidate is differentiated and
//! checked by the kernel; unsupported factorizations remain errors.

use crate::ast::Expr;
use crate::bigint::BigInt;
use crate::poly::{Poly, VarKind};
use crate::rational::Rational;

/// A univariate rational function P(x)/Q(x), in ascending coefficient order.
#[derive(Clone, Debug)]
pub struct RationalFunc {
    pub num: Vec<Rational>,
    pub den: Vec<Rational>,
}

impl RationalFunc {
    pub fn new(num: Vec<Rational>, den: Vec<Rational>) -> RationalFunc {
        RationalFunc { num, den }
    }
}

fn trim(v: &mut Vec<Rational>) {
    while v.len() > 1 && v.last().map(|c| c.is_zero()).unwrap_or(false) {
        v.pop();
    }
    if v.is_empty() {
        v.push(Rational::zero());
    }
}

fn deg(v: &[Rational]) -> usize {
    let mut d = v.len();
    while d > 0 && v[d - 1].is_zero() {
        d -= 1;
    }
    d.saturating_sub(1)
}

fn is_zero_poly(v: &[Rational]) -> bool {
    v.iter().all(|c| c.is_zero())
}

fn poly_mul(a: &[Rational], b: &[Rational]) -> Vec<Rational> {
    let mut out = vec![Rational::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        for (j, bj) in b.iter().enumerate() {
            out[i + j] = &out[i + j] + &(ai * bj);
        }
    }
    trim(&mut out);
    out
}

fn poly_pow(base: &[Rational], exp: usize) -> Vec<Rational> {
    let mut result = vec![Rational::one()];
    for _ in 0..exp {
        result = poly_mul(&result, base);
    }
    result
}

fn poly_div(num: &[Rational], den: &[Rational]) -> (Vec<Rational>, Vec<Rational>) {
    let mut divisor = den.to_vec();
    trim(&mut divisor);
    assert!(!is_zero_poly(&divisor), "division by zero polynomial");
    let dn = deg(&divisor);
    let mut rem = num.to_vec();
    trim(&mut rem);
    let mut quo = vec![Rational::zero(); deg(&rem).saturating_sub(dn) + 1];
    let lead = divisor[dn].clone();
    while !is_zero_poly(&rem) && deg(&rem) >= dn {
        let rd = deg(&rem);
        let shift = rd - dn;
        let coef = &rem[rd] / &lead;
        quo[shift] = coef.clone();
        for (i, dc) in divisor.iter().enumerate() {
            rem[i + shift] = &rem[i + shift] - &(&coef * dc);
        }
        trim(&mut rem);
    }
    trim(&mut quo);
    (quo, rem)
}

fn poly_eval(c: &[Rational], x: &Rational) -> Rational {
    let mut acc = Rational::zero();
    for coeff in c.iter().rev() {
        acc = &(&acc * x) + coeff;
    }
    acc
}

fn div_linear_exact(poly: &[Rational], root: &Rational) -> Option<Vec<Rational>> {
    if poly.len() <= 1 || !poly_eval(poly, root).is_zero() {
        return None;
    }
    let mut q = vec![Rational::zero(); poly.len() - 1];
    let mut carry = Rational::zero();
    for i in (1..poly.len()).rev() {
        q[i - 1] = &poly[i] + &carry;
        carry = &q[i - 1] * root;
    }
    trim(&mut q);
    Some(q)
}

fn coeffs_to_expr(c: &[Rational], var: &str) -> Expr {
    let mut sum = Expr::num(0);
    for (i, coeff) in c.iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let mut term = Expr::Num(coeff.clone());
        for _ in 0..i {
            term = Expr::mul(term, Expr::sym(var));
        }
        sum = Expr::add(sum, term);
    }
    sum
}

/// Integrate P(x)/Q(x) with exact rational coefficients.
pub fn integrate_rational(num: &[Rational], den: &[Rational], var: &str) -> Result<Expr, String> {
    let mut numerator = num.to_vec();
    let mut denominator = den.to_vec();
    trim(&mut numerator);
    trim(&mut denominator);
    if is_zero_poly(&denominator) {
        return Err("分母恒为零".into());
    }

    let (quotient, remainder) = poly_div(&numerator, &denominator);
    let mut result = integrate_poly(&quotient, var);
    if !is_zero_poly(&remainder) {
        result = Expr::add(result, integrate_proper(&remainder, &denominator, var)?);
    }

    let original = Expr::div(coeffs_to_expr(&numerator, var), coeffs_to_expr(&denominator, var));
    verify_candidate(&original, &result, var)?;
    Ok(result)
}

fn integrate_poly(c: &[Rational], var: &str) -> Expr {
    let mut sum = Expr::num(0);
    for (i, coeff) in c.iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        let n = i + 1;
        let divisor = Rational::from_i64(n as i64);
        sum = Expr::add(
            sum,
            Expr::mul(
                Expr::Num(coeff / &divisor),
                Expr::pow(Expr::sym(var), Expr::num(n as i64)),
            ),
        );
    }
    sum
}

/// Integrate a proper fraction if Q is a product of rational linear factors,
/// or a single irreducible quadratic with rational square completion.
fn integrate_proper(rem: &[Rational], den: &[Rational], var: &str) -> Result<Expr, String> {
    let roots = rational_roots_complete(den);
    if !roots.is_empty() {
        let mut factors = Vec::new();
        for root in roots {
            let mut remaining = den.to_vec();
            let mut multiplicity = 0;
            while let Some(next) = div_linear_exact(&remaining, &root) {
                remaining = next;
                multiplicity += 1;
            }
            if multiplicity > 0 {
                factors.push((root, multiplicity));
            }
            if deg(&remaining) == deg(den) {
                return Err("分母线性因子提取失败".into());
            }
        }
        let mut check = den.to_vec();
        for (root, multiplicity) in &factors {
            for _ in 0..*multiplicity {
                check = div_linear_exact(&check, root)
                    .ok_or_else(|| "分母未能完全分解为有理一次因子".to_string())?;
            }
        }
        if deg(&check) != 0 {
            return Err("分母未能完全分解为有理一次因子".into());
        }
        return integrate_linear_factors(rem, den, &factors, var);
    }

    if deg(den) == 2 {
        return integrate_irreducible_quadratic(rem, den, var);
    }
    Err("有理积分子集仅支持有理一次因子或单个不可约二次因子；该分母无法完整分解".into())
}

/// Use the rational-root theorem only as a candidate generator, then divide
/// every candidate out exactly and require reconstruction to a constant.
fn rational_roots_complete(poly: &[Rational]) -> Vec<Rational> {
    if deg(poly) == 0 {
        return Vec::new();
    }
    let mut common_den = BigInt::one();
    for c in poly {
        let g = common_den.gcd(&c.den);
        common_den = (&common_den / &g) * &c.den;
    }
    let scale = Rational::new(common_den, BigInt::one()).expect("positive denominator scale");
    let integer_poly: Vec<Rational> = poly.iter().map(|c| c * &scale).collect();
    let candidates = crate::matrix::rational_roots(&integer_poly);
    let mut roots: Vec<Rational> = candidates.into_iter().map(|(r, _)| r).collect();
    roots.sort();
    roots.dedup();
    roots
}

fn integrate_linear_factors(
    rem: &[Rational],
    den: &[Rational],
    factors: &[(Rational, usize)],
    var: &str,
) -> Result<Expr, String> {
    let n = deg(den);
    let mut basis = Vec::with_capacity(n);
    for (root, multiplicity) in factors {
        let mut reduced = den.to_vec();
        for order in 1..=*multiplicity {
            reduced = div_linear_exact(&reduced, root)
                .ok_or_else(|| "内部错误：线性因子除法失败".to_string())?;
            basis.push((root.clone(), order, reduced.clone()));
        }
    }
    if basis.len() != n {
        return Err("分母线性因子重数与次数不匹配".into());
    }

    // Solve rem = sum A_(r,k) * den/(x-r)^k over Q exactly.
    let mut augmented = vec![vec![Rational::zero(); n + 1]; n];
    for row in 0..n {
        for col in 0..n {
            if row < basis[col].2.len() {
                augmented[row][col] = basis[col].2[row].clone();
            }
        }
        if row < rem.len() {
            augmented[row][n] = rem[row].clone();
        }
    }
    let coefficients = solve_square(augmented)?;

    let mut sum = Expr::num(0);
    for ((root, order, _), coefficient) in basis.iter().zip(coefficients) {
        if coefficient.is_zero() {
            continue;
        }
        let offset = Expr::sub(Expr::sym(var), Expr::Num(root.clone()));
        let term = if *order == 1 {
            Expr::mul(
                Expr::Num(coefficient),
                Expr::call("ln", vec![Expr::call("abs", vec![offset])]),
            )
        } else {
            let divisor = Rational::from_i64(1 - *order as i64);
            Expr::div(
                Expr::Num(&coefficient / &divisor),
                Expr::pow(offset, Expr::num((*order - 1) as i64)),
            )
        };
        sum = Expr::add(sum, term);
    }
    Ok(sum)
}

fn solve_square(mut a: Vec<Vec<Rational>>) -> Result<Vec<Rational>, String> {
    let n = a.len();
    for col in 0..n {
        let pivot = (col..n)
            .find(|&row| !a[row][col].is_zero())
            .ok_or_else(|| "部分分式线性系统奇异".to_string())?;
        a.swap(col, pivot);
        let scale = a[col][col].clone();
        for j in col..=n {
            a[col][j] = &a[col][j] / &scale;
        }
        for row in 0..n {
            if row == col || a[row][col].is_zero() {
                continue;
            }
            let scale = a[row][col].clone();
            for j in col..=n {
                a[row][j] = &a[row][j] - &(&scale * &a[col][j]);
            }
        }
    }
    Ok((0..n).map(|i| a[i][n].clone()).collect())
}

fn integrate_irreducible_quadratic(rem: &[Rational], den: &[Rational], var: &str) -> Result<Expr, String> {
    let a = den[2].clone();
    let b = den[1].clone();
    let c = den[0].clone();
    let disc = &b * &b - &(Rational::from_i64(4) * &a * &c);
    if !disc.is_neg() {
        return Err("二次分母含有理根但无法生成完整线性分解".into());
    }
    let p = rem.get(1).cloned().unwrap_or_else(Rational::zero);
    let q = rem.first().cloned().unwrap_or_else(Rational::zero);
    let alpha = &p / &(Rational::from_i64(2) * &a);
    let beta = &q - &(&alpha * &b);
    let mut result = Expr::num(0);
    if !alpha.is_zero() {
        let polynomial = coeffs_to_expr(den, var);
        result = Expr::add(
            result,
            Expr::mul(
                Expr::Num(alpha),
                Expr::call("ln", vec![Expr::call("abs", vec![polynomial])]),
            ),
        );
    }
    if !beta.is_zero() {
        let four = Rational::from_i64(4);
        let k2 = &(&four * &a * &c - &b * &b) / &(&four * &a * &a);
        let k = rational_sqrt_pos(&k2)
            .ok_or_else(|| "不可约二次的平方完成含无理平方根，当前有理系数层不支持".to_string())?;
        let shift = &b / &(Rational::from_i64(2) * &a);
        let coeff = &beta / &(&a * &k);
        let arg = Expr::div(
            Expr::add(Expr::sym(var), Expr::Num(shift)),
            Expr::Num(k),
        );
        result = Expr::add(
            result,
            Expr::mul(Expr::Num(coeff), Expr::call("atan", vec![arg])),
        );
    }
    Ok(result)
}

fn rational_sqrt_pos(q: &Rational) -> Option<Rational> {
    if q.is_neg() {
        return None;
    }
    if q.num.is_perfect_square() && q.den.is_perfect_square() {
        Rational::new(q.num.isqrt(), q.den.isqrt()).ok()
    } else {
        None
    }
}

/// Lower a Math IR expression to a univariate rational function and integrate
/// it if both numerator and denominator contain only the requested variable.
pub fn integrate_expr(e: &Expr, var: &str) -> Result<Expr, String> {
    let mut lowerer = crate::normalize::Lowerer::new();
    let rf = lowerer.lower(e).map_err(|m| format!("无法下降为有理函数：{m}"))?;
    let num = poly_to_coeffs(&rf.num, &lowerer, var)?;
    let den = poly_to_coeffs(&rf.den, &lowerer, var)?;
    integrate_rational(&num, &den, var)
}

fn poly_to_coeffs(poly: &Poly, lowerer: &crate::normalize::Lowerer, var: &str) -> Result<Vec<Rational>, String> {
    let var_id = lowerer.vt.kinds.iter().position(|kind| matches!(kind, VarKind::Free(name) if name == var));
    let mut max_degree = 0usize;
    for mono in poly.terms.keys() {
        if !mono.exp.is_zero() {
            return Err("含指数累加器，不是有理多项式".into());
        }
        for (i, exponent) in mono.vars.iter().enumerate() {
            if *exponent > 0 && Some(i) != var_id {
                return Err("含其他自由变量或超越函数，不是目标变量的有理函数".into());
            }
        }
        if let Some(i) = var_id {
            max_degree = max_degree.max(mono.vars[i] as usize);
        }
    }
    let mut coeffs = vec![Rational::zero(); max_degree + 1];
    for (mono, coefficient) in &poly.terms {
        let degree = var_id.map(|i| mono.vars[i] as usize).unwrap_or(0);
        coeffs[degree] = &coeffs[degree] + coefficient;
    }
    trim(&mut coeffs);
    Ok(coeffs)
}

pub(crate) fn verify_candidate(original: &Expr, candidate: &Expr, var: &str) -> Result<(), String> {
    let derivative = crate::calculus::diff(candidate, var)
        .map_err(|e| format!("候选原函数求导失败：{e}"))?;
    let normalized = rewrite_log_abs_derivative(&derivative.expr);

    // For rational candidates, clear denominators first. This lets the kernel
    // compare exact polynomials without confusing equivalent pole forms.
    // Requiring the derivative denominator to divide a power of the original
    // denominator rules out any new real poles.
    if let (Ok((dnum, dden)), Ok((onum, oden))) = (
        rational_expr_from_input(&normalized, var),
        rational_expr_from_input(original, var),
    ) {
        let mut covered = false;
        for power in 1..=16 {
            let (_, remainder) = poly_div(&poly_pow(&oden, power), &dden);
            if is_zero_poly(&remainder) {
                covered = true;
                break;
            }
        }
        if !covered {
            return Err("候选导数包含原式定义域之外的额外极点".into());
        }
        let lhs = poly_mul(&dnum, &oden);
        let rhs = poly_mul(&onum, &dden);
        let report = crate::kernel::verify(
            &format!("{} = {}", coeffs_to_expr(&lhs, var), coeffs_to_expr(&rhs, var)),
            &crate::kernel::Options { use_lean: false, max_points: 2000 },
        );
        if matches!(report.verdict, crate::kernel::Verdict::Exact | crate::kernel::Verdict::Proven) {
            return Ok(());
        }
        return Err(format!("候选原函数的导数未获精确复核：{}", report.headline));
    }

    let report = crate::kernel::verify(
        &format!("{} = {}", normalized, original),
        &crate::kernel::Options { use_lean: false, max_points: 2000 },
    );
    if matches!(report.verdict, crate::kernel::Verdict::Exact | crate::kernel::Verdict::Proven) {
        Ok(())
    } else {
        Err(format!("候选原函数的导数未获精确复核：{}", report.headline))
    }
}

/// d ln|u| = sign(u) du / |u| = du/u for u != 0. The excluded points are
/// precisely poles of the original rational integrand.
fn rewrite_log_abs_derivative(e: &Expr) -> Expr {
    match e {
        Expr::Div(numerator, denominator) => {
            let numerator = rewrite_log_abs_derivative(numerator);
            let denominator = rewrite_log_abs_derivative(denominator);
            if let Expr::Call(name, args) = &denominator {
                if name == "abs" && args.len() == 1 {
                    if let Some(remainder) = remove_sign_factor(&numerator, &args[0]) {
                        return Expr::div(remainder, args[0].clone());
                    }
                }
            }
            Expr::div(numerator, denominator)
        }
        Expr::Add(a, b) => Expr::add(rewrite_log_abs_derivative(a), rewrite_log_abs_derivative(b)),
        Expr::Sub(a, b) => Expr::sub(rewrite_log_abs_derivative(a), rewrite_log_abs_derivative(b)),
        Expr::Mul(a, b) => Expr::mul(rewrite_log_abs_derivative(a), rewrite_log_abs_derivative(b)),
        Expr::Neg(a) => Expr::neg(rewrite_log_abs_derivative(a)),
        Expr::Pow(a, b) => Expr::pow(rewrite_log_abs_derivative(a), rewrite_log_abs_derivative(b)),
        Expr::Call(name, args) => Expr::call(name, args.iter().map(rewrite_log_abs_derivative).collect()),
        _ => e.clone(),
    }
}

fn remove_sign_factor(e: &Expr, argument: &Expr) -> Option<Expr> {
    if matches!(e, Expr::Call(name, args) if name == "sign" && args.len() == 1 && args[0] == *argument) {
        return Some(Expr::num(1));
    }
    match e {
        Expr::Mul(a, b) => {
            if let Some(rest) = remove_sign_factor(a, argument) {
                Some(Expr::mul(rest, (**b).clone()))
            } else if let Some(rest) = remove_sign_factor(b, argument) {
                Some(Expr::mul((**a).clone(), rest))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn rational_expr_from_input(e: &Expr, var: &str) -> Result<(Vec<Rational>, Vec<Rational>), String> {
    let mut lowerer = crate::normalize::Lowerer::new();
    let rf = lowerer.lower(e)?;
    Ok((poly_to_coeffs(&rf.num, &lowerer, var)?, poly_to_coeffs(&rf.den, &lowerer, var)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn r(n: i64) -> Rational { Rational::from_i64(n) }
    fn rat(p: i64, q: i64) -> Rational {
        Rational::new(BigInt::from_i64(p), BigInt::from_i64(q)).unwrap()
    }
    fn ex(s: &str) -> Expr { parse(&format!("{} = 0", s)).unwrap().claim.lhs }

    #[test]
    fn poly_div_basic() {
        let (q, rem) = poly_div(&[r(1), r(2), r(1)], &[r(1), r(1)]);
        assert_eq!(q, vec![r(1), r(1)]);
        assert!(is_zero_poly(&rem));
    }

    #[test]
    fn integrates_polynomial_quotient_and_simple_pole() {
        let anti = integrate_rational(&[r(0), r(0), r(1)], &[r(-1), r(1)], "x").unwrap();
        assert!(anti.to_string().contains("ln"));
    }

    #[test]
    fn integrates_repeated_linear_poles() {
        // x/(x-1)^2 = 1/(x-1) + 1/(x-1)^2.
        let anti = integrate_rational(&[r(0), r(1)], &[r(1), r(-2), r(1)], "x").unwrap();
        let text = anti.to_string();
        assert!(text.contains("ln") && text.contains("x - 1"), "{text}");
        assert!(text.contains("^1") || text.contains("x - 1"), "{text}");
    }

    #[test]
    fn integrates_repeated_poles_with_rational_roots() {
        // 2x/(2x-1)^2 has the rational root 1/2 with multiplicity two.
        let anti = integrate_rational(
            &[r(0), r(2)],
            &[r(1), r(-4), r(4)],
            "x",
        ).unwrap();
        assert!(anti.to_string().contains("ln"));
    }

    #[test]
    fn rational_expr_path_lowers_num_and_den() {
        let anti = integrate_expr(&ex("(x+1)/(x-1)^2"), "x").unwrap();
        assert!(anti.to_string().contains("ln"));
    }

    #[test]
    fn integrates_quadratic_reciprocal() {
        let anti = integrate_rational(&[r(1)], &[r(1), r(0), r(1)], "x").unwrap();
        assert!(anti.to_string().contains("atan"));
    }

    #[test]
    fn rejects_incomplete_or_unsupported_factorization() {
        let error = integrate_rational(&[r(1)], &[r(1), r(0), r(0), r(1)], "x").unwrap_err();
        assert!(error.contains("分解") || error.contains("二次"), "{error}");
    }

    #[test]
    fn denominator_zero_is_rejected() {
        assert!(integrate_rational(&[r(1)], &[r(0)], "x").is_err());
    }

    #[test]
    fn rational_helper_handles_fractional_coefficients() {
        let roots = rational_roots_complete(&[rat(-1, 2), r(1)]);
        assert_eq!(roots, vec![rat(1, 2)]);
    }

    #[test]
    fn quadratic_with_linear_numerator_is_integrated() {
        let anti = integrate_rational(&[r(1), r(1)], &[r(1), r(0), r(1)], "x").unwrap();
        assert!(anti.to_string().contains("ln") && anti.to_string().contains("atan"));
    }

    #[test]
    fn helper_round_trip_is_univariate() {
        let e = ex("(x+1)/(x-1)^2");
        let (num, den) = rational_expr_from_input(&e, "x").unwrap();
        assert_eq!(num, vec![r(1), r(1)]);
        assert_eq!(den, vec![r(1), r(-2), r(1)]);
    }
}
