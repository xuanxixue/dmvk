//! Exact integration for a bounded subset of univariate rational functions.
//!
//! This module is not a general Risch algorithm. It integrates polynomial
//! quotients whose proper-fraction denominator can be decomposed into rational
//! linear and irreducible quadratic factors (including repeated poles).
//! Factor discovery is bounded; unsupported irreducible factors remain errors.
//! Every returned candidate is differentiated and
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

/// Re-checkable certificate for an antiderivative in the supported rational
/// function subset. The certificate stores the original expression and the
/// candidate; verification differentiates the candidate and asks the exact
/// kernel to compare it with the integrand. This is an audit object, not a
/// general Risch proof object.
#[derive(Clone, Debug)]
pub struct IntegrationCertificate {
    pub integrand: Expr,
    pub antiderivative: Expr,
    pub variable: String,
}

impl IntegrationCertificate {
    pub fn verify(&self) -> Result<(), String> {
        verify_candidate(&self.integrand, &self.antiderivative, &self.variable)
    }

    /// Portable certificate payload; it records the claim and candidate, while
    /// verification always recomputes the derivative and exact equivalence.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"scheme\":\"dmvk-integration-derivative-v1\",\"integrand\":{},\"antiderivative\":{},\"variable\":{}}}",
            crate::json::quote(&self.integrand.to_string()),
            crate::json::quote(&self.antiderivative.to_string()),
            crate::json::quote(&self.variable),
        )
    }

    pub fn from_json(input: &str) -> Result<Self, String> {
        let value = crate::json::parse(input).map_err(|e| format!("invalid integration certificate JSON: {}", e))?;
        if value.string("scheme").as_deref() != Some("dmvk-integration-derivative-v1") {
            return Err("unsupported integration certificate scheme".into());
        }
        let integrand_text = value.string("integrand").ok_or("certificate integrand must be a string")?;
        let antiderivative_text = value.string("antiderivative").ok_or("certificate antiderivative must be a string")?;
        let variable = value.string("variable").ok_or("certificate variable must be a string")?;
        if variable.is_empty() || variable.len() > 128
            || !variable.chars().next().map(|c| c.is_ascii_alphabetic() || c == '_').unwrap_or(false)
            || !variable.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return Err("certificate variable is not a supported identifier".into());
        }
        let parse_expr = |text: &str| {
            crate::parser::parse(&format!("{} = 0", text))
                .map(|parsed| parsed.claim.lhs)
                .map_err(|e| format!("certificate expression parse failed: {}", e))
        };
        Ok(Self {
            integrand: parse_expr(&integrand_text)?,
            antiderivative: parse_expr(&antiderivative_text)?,
            variable,
        })
    }
}

#[derive(Clone, Debug)]
pub struct CertifiedIntegral {
    pub antiderivative: Expr,
    pub certificate: IntegrationCertificate,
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
    Ok(integrate_rational_certified(num, den, var)?.antiderivative)
}

/// Integrate an exact rational function and return a certificate that can be
/// independently rechecked by calling IntegrationCertificate::verify.
pub fn integrate_rational_certified(
    num: &[Rational],
    den: &[Rational],
    var: &str,
) -> Result<CertifiedIntegral, String> {
    let mut numerator = num.to_vec();
    let mut denominator = den.to_vec();
    trim(&mut numerator);
    trim(&mut denominator);
    if is_zero_poly(&denominator) {
        return Err("分母恒为零".into());
    }

    // A logarithmic derivative is integrable without factoring the
    // denominator. This also covers irreducible factors outside the bounded
    // linear/quadratic factor search below: c * Q'/Q = c * d(ln|Q|)/dx.
    if let Some(scale) = proportional_polynomial(&numerator, &poly_derivative(&denominator)) {
        let polynomial = coeffs_to_expr(&denominator, var);
        let antiderivative = Expr::mul(
            Expr::Num(scale),
            Expr::call("ln", vec![Expr::call("abs", vec![polynomial])]),
        );
        let original = Expr::div(
            coeffs_to_expr(&numerator, var),
            coeffs_to_expr(&denominator, var),
        );
        let certificate = IntegrationCertificate {
            integrand: original,
            antiderivative: antiderivative.clone(),
            variable: var.to_string(),
        };
        certificate.verify()?;
        return Ok(CertifiedIntegral { antiderivative, certificate });
    }

    let (quotient, remainder) = poly_div(&numerator, &denominator);
    let mut result = integrate_poly(&quotient, var);
    if !is_zero_poly(&remainder) {
        result = Expr::add(result, integrate_proper(&remainder, &denominator, var)?);
    }

    let original = Expr::div(coeffs_to_expr(&numerator, var), coeffs_to_expr(&denominator, var));
    let certificate = IntegrationCertificate {
        integrand: original,
        antiderivative: result.clone(),
        variable: var.to_string(),
    };
    certificate.verify()?;
    Ok(CertifiedIntegral { antiderivative: result, certificate })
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

#[derive(Clone, Debug)]
struct Factor {
    coefficients: Vec<Rational>,
    multiplicity: usize,
}

/// Integrate using exact coefficient matching for mixed linear and quadratic
/// partial fractions, including repeated factors.
fn integrate_proper(rem: &[Rational], den: &[Rational], var: &str) -> Result<Expr, String> {
    let mut factors = Vec::new();
    factor_supported(den, &mut factors)?;
    integrate_factors(rem, den, &factors, var)
}

fn monic(poly: &[Rational]) -> Vec<Rational> {
    let mut p = poly.to_vec();
    trim(&mut p);
    if !is_zero_poly(&p) {
        let lead = p[deg(&p)].clone();
        for c in &mut p { *c = &*c / &lead; }
    }
    p
}

fn poly_derivative(poly: &[Rational]) -> Vec<Rational> {
    if poly.len() < 2 { return vec![Rational::zero()]; }
    (1..poly.len()).map(|i| &poly[i] * &Rational::from_i64(i as i64)).collect()
}

fn proportional_polynomial(a: &[Rational], b: &[Rational]) -> Option<Rational> {
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    trim(&mut a);
    trim(&mut b);
    if is_zero_poly(&b) || a.len() != b.len() {
        return None;
    }
    let pivot = (0..b.len()).rev().find(|&i| !b[i].is_zero())?;
    let scale = &a[pivot] / &b[pivot];
    a.iter().zip(&b).all(|(left, right)| left == &(right * &scale)).then_some(scale)
}

fn poly_gcd(a: &[Rational], b: &[Rational]) -> Vec<Rational> {
    let mut a = a.to_vec();
    let mut b = b.to_vec();
    while !is_zero_poly(&b) {
        let (_, r) = poly_div(&a, &b);
        a = b;
        b = r;
    }
    monic(&a)
}

fn add_factor(factors: &mut Vec<Factor>, coefficients: Vec<Rational>) {
    if let Some(existing) = factors.iter_mut().find(|f| f.coefficients == coefficients) {
        existing.multiplicity += 1;
    } else {
        factors.push(Factor { coefficients, multiplicity: 1 });
    }
}

/// Rational roots plus square-free splitting discover repeated irreducible
/// quadratics. A square-free residual of degree > 2 is unsupported.
fn factor_supported(poly: &[Rational], factors: &mut Vec<Factor>) -> Result<(), String> {
    let mut remaining = monic(poly);
    if deg(&remaining) > 32 {
        return Err("有理积分的分母次数超过 32 的资源上限".into());
    }
    for root in rational_roots_complete(&remaining) {
        while let Some(next) = div_linear_exact(&remaining, &root) {
            add_factor(factors, vec![-&root, Rational::one()]);
            remaining = next;
        }
    }
    if deg(&remaining) == 0 { return Ok(()); }
    if deg(&remaining) == 2 {
        let disc = &remaining[1] * &remaining[1]
            - &(Rational::from_i64(4) * &remaining[0] * &remaining[2]);
        if disc.is_neg() {
            add_factor(factors, remaining);
            return Ok(());
        }
        return Err("二次分母尚未分解为受支持的实线性因子".into());
    }
    // Split even quartics x^4 + p*x^2 + q when their quadratic
    // discriminant is a rational square, then validate both factors.
    if deg(&remaining) == 4 && remaining[1].is_zero() && remaining[3].is_zero() {
        let p = remaining[2].clone();
        let q = remaining[0].clone();
        let discriminant = &p * &p - &(Rational::from_i64(4) * &q);
        if let Some(root) = rational_sqrt_pos(&discriminant) {
            let two = Rational::from_i64(2);
            let left = vec![(&p + &root) / &two, Rational::zero(), Rational::one()];
            let right = vec![(&p - &root) / &two, Rational::zero(), Rational::one()];
            factor_supported(&left, factors)?;
            factor_supported(&right, factors)?;
            return Ok(());
        }
    }
    let repeated = poly_gcd(&remaining, &poly_derivative(&remaining));
    if deg(&repeated) > 0 {
        let (quotient, remainder) = poly_div(&remaining, &repeated);
        if !is_zero_poly(&remainder) { return Err("平方自由分解余式非零".into()); }
        factor_supported(&repeated, factors)?;
        factor_supported(&quotient, factors)?;
        return Ok(());
    }
    Err("分母含尚不支持分解的高次平方自由因子；未宣称不可初等积分".into())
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

fn integrate_factors(
    rem: &[Rational],
    den: &[Rational],
    factors: &[Factor],
    var: &str,
) -> Result<Expr, String> {
    let n = deg(den);
    let mut basis = Vec::with_capacity(n);
    for factor in factors {
        let mut reduced = den.to_vec();
        for order in 1..=factor.multiplicity {
            let (quotient, remainder) = poly_div(&reduced, &factor.coefficients);
            if !is_zero_poly(&remainder) { return Err("部分分式因子除法余式非零".into()); }
            reduced = quotient;
            for power in 0..deg(&factor.coefficients) {
                let mut shifted = vec![Rational::zero(); power];
                shifted.extend(reduced.iter().cloned());
                basis.push((factor, order, power, shifted));
            }
        }
    }
    if basis.len() != n {
        return Err("分母因子重数与次数不匹配".into());
    }

    // Solve rem = sum A_(r,k) * den/(x-r)^k over Q exactly.
    let mut augmented = vec![vec![Rational::zero(); n + 1]; n];
    for row in 0..n {
        for col in 0..n {
            if row < basis[col].3.len() {
                augmented[row][col] = basis[col].3[row].clone();
            }
        }
        if row < rem.len() {
            augmented[row][n] = rem[row].clone();
        }
    }
    let coefficients = solve_square(augmented)?;

    let mut sum = Expr::num(0);
    for ((factor, order, power, _), coefficient) in basis.iter().zip(coefficients) {
        if coefficient.is_zero() {
            continue;
        }
        let term = if deg(&factor.coefficients) == 2 {
            let mut numerator = vec![Rational::zero(); 2];
            numerator[*power] = coefficient;
            integrate_quadratic_power(&numerator, &factor.coefficients, *order, var)?
        } else if *order == 1 {
            Expr::mul(
                Expr::Num(coefficient),
                Expr::call("ln", vec![Expr::call("abs", vec![coeffs_to_expr(&factor.coefficients, var)])]),
            )
        } else {
            let divisor = Rational::from_i64(1 - *order as i64);
            Expr::div(
                Expr::Num(&coefficient / &divisor),
                Expr::pow(coeffs_to_expr(&factor.coefficients, var), Expr::num((*order - 1) as i64)),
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

fn integrate_quadratic_power(rem: &[Rational], den: &[Rational], order: usize, var: &str) -> Result<Expr, String> {
    let a = den[2].clone();
    let b = den[1].clone();
    let c = den[0].clone();
    let disc = &b * &b - &(Rational::from_i64(4) * &a * &c);
    if !disc.is_neg() {
        return Err("二次部分分式要求负判别式".into());
    }
    let p = rem.get(1).cloned().unwrap_or_else(Rational::zero);
    let q = rem.first().cloned().unwrap_or_else(Rational::zero);
    let alpha = &p / &(Rational::from_i64(2) * &a);
    let beta = &q - &(&alpha * &b);
    let mut result = Expr::num(0);
    if !alpha.is_zero() {
        let polynomial = coeffs_to_expr(den, var);
        let term = if order == 1 {
            Expr::mul(
                Expr::Num(alpha),
                Expr::call("ln", vec![Expr::call("abs", vec![polynomial])]),
            )
        } else {
            Expr::div(
                Expr::Num(&alpha / &Rational::from_i64(1 - order as i64)),
                Expr::pow(polynomial, Expr::num((order - 1) as i64)),
            )
        };
        result = Expr::add(result, term);
    }
    if !beta.is_zero() {
        let four = Rational::from_i64(4);
        let k2 = &(&four * &a * &c - &b * &b) / &(&four * &a * &a);
        let k = rational_sqrt_pos(&k2)
            .ok_or_else(|| "不可约二次的平方完成含无理平方根，当前有理系数层不支持".to_string())?;
        let shift = &b / &(Rational::from_i64(2) * &a);
        let coeff = Rational::one() / &(&a * &k);
        let centered = Expr::add(Expr::sym(var), Expr::Num(shift));
        let arg = Expr::div(centered.clone(), Expr::Num(k));
        let mut reciprocal_integral = Expr::mul(Expr::Num(coeff), Expr::call("atan", vec![arg]));
        // J_m = t/[2*a*k²*(m-1)*Q^(m-1)]
        //       + (2m-3)/[2*a*k²*(m-1)] * J_(m-1).
        // This Hermite recurrence removes repeated quadratic poles exactly.
        for m in 2..=order {
            let divisor = Rational::from_i64(2 * (m as i64 - 1)) * &a * &k2;
            let rational_term = Expr::div(
                centered.clone(),
                Expr::mul(
                    Expr::Num(divisor.clone()),
                    Expr::pow(coeffs_to_expr(den, var), Expr::num((m - 1) as i64)),
                ),
            );
            reciprocal_integral = Expr::add(rational_term, Expr::mul(
                Expr::Num(Rational::from_i64(2 * m as i64 - 3) / &divisor),
                reciprocal_integral,
            ));
        }
        result = Expr::add(result, Expr::mul(Expr::Num(beta), reciprocal_integral));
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
    Ok(integrate_expr_certified(e, var)?.antiderivative)
}

/// Expression-level entry point returning the exact derivative-check
/// certificate alongside the antiderivative.
pub fn integrate_expr_certified(e: &Expr, var: &str) -> Result<CertifiedIntegral, String> {
    let mut lowerer = crate::normalize::Lowerer::new();
    let rf = lowerer.lower(e).map_err(|m| format!("无法下降为有理函数：{m}"))?;
    let num = poly_to_coeffs(&rf.num, &lowerer, var)?;
    let den = poly_to_coeffs(&rf.den, &lowerer, var)?;
    integrate_rational_certified(&num, &den, var)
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
    // A derivative identity alone cannot certify an antiderivative on the
    // integrand domain: simplification can erase poles from the candidate.
    // Check these obligations before any cancellation or equality test.
    let assumptions = verify_candidate_domain(original, candidate, &derivative.expr, &normalized, var)?;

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

    let relation = if assumptions.is_empty() {
        format!("{} = {}", normalized, original)
    } else {
        format!("{} = {} where {}", normalized, original, assumptions.join(", "))
    };
    let report = crate::kernel::verify(
        &relation,
        &crate::kernel::Options { use_lean: false, max_points: 2000 },
    );
    if matches!(report.verdict, crate::kernel::Verdict::Exact | crate::kernel::Verdict::Proven) {
        Ok(())
    } else {
        Err(format!("候选原函数的导数未获精确复核：{}", report.headline))
    }
}

/// Check that a candidate and its derivative introduce no domain restriction
/// beyond the integrand. Nonzero polynomial obligations may be factored
/// differently: exact gcd stripping proves zero-set inclusion without solving
/// for roots or expanding large denominator powers.
fn verify_candidate_domain(
    original: &Expr, candidate: &Expr, derivative: &Expr, normalized: &Expr, var: &str,
) -> Result<Vec<String>, String> {
    use crate::domain::{domain_of, Cond};
    let available = domain_of(original);
    let mut required = domain_of(candidate);
    required.extend(domain_of(derivative));
    required.extend(domain_of(normalized));
    let parse_key = |text: &str| {
        crate::parser::parse(&format!("{} = 0", text)).ok().map(|p| p.claim.lhs)
    };
    let nonzero_factors: Vec<Vec<Rational>> = available.iter().filter_map(|c| {
        if matches!(c, Cond::NonZero(_) | Cond::Pos(_)) {
            let e = parse_key(c.expr_key())?;
            rational_expr_from_input(&e, var).ok().map(|(num, _)| num)
        } else { None }
    }).collect();
    for obligation in &required {
        if available.contains(obligation) { continue; }
        let stronger_positive = available.contains(&Cond::Pos(obligation.expr_key().to_string()));
        if stronger_positive && matches!(obligation, Cond::NonZero(_) | Cond::NonNeg(_)) { continue; }
        if let Cond::NonZero(text) = obligation {
            if let Some(e) = parse_key(text) {
                if let Ok((mut needed, _)) = rational_expr_from_input(&e, var) {
                    if !is_zero_poly(&needed) {
                        for factor in &nonzero_factors {
                            if is_zero_poly(factor) { continue; }
                            loop {
                                let shared = poly_gcd(&needed, factor);
                                if deg(&shared) == 0 { break; }
                                needed = poly_div(&needed, &shared).0;
                            }
                        }
                        if deg(&needed) == 0 { continue; }
                    }
                }
            }
        }
        return Err(format!("候选原函数或导数引入未被原式覆盖的定义域条件：{}", obligation.describe()));
    }
    let mut assumptions = Vec::new();
    for condition in available.union(&required) {
        match condition {
            Cond::InUnit(key) => {
                assumptions.push(format!("({}) >= -1", key));
                assumptions.push(format!("({}) <= 1", key));
            }
            _ => assumptions.push(condition.describe()),
        }
    }
    Ok(assumptions)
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
    fn integrates_logarithmic_derivative_without_factoring_cubic() {
        // (3*x^2+2)/(x^3+2*x+5) = d/dx ln|x^3+2*x+5|. The
        // denominator has no rational root, so the bounded factor search
        // cannot decompose it into supported linear/quadratic factors.
        let result = integrate_rational_certified(
            &[r(2), r(0), r(3)],
            &[r(5), r(2), r(0), r(1)],
            "x",
        ).unwrap();
        assert!(result.antiderivative.to_string().contains("ln"));
        result.certificate.verify().unwrap();
    }

    #[test]
    fn integrates_repeated_linear_poles() {
        // x/(x-1)^2 = 1/(x-1) + 1/(x-1)^2.
        let result = integrate_rational_certified(&[r(0), r(1)], &[r(1), r(-2), r(1)], "x").unwrap();
        result.certificate.verify().unwrap();
        let anti = result.antiderivative;
        let text = anti.to_string();
        assert!(text.contains("ln"), "{text}");
        assert!(text.contains("^1"), "repeated pole term missing: {text}");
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
    fn certified_integral_can_be_rechecked_and_detects_tampering() {
        let result = integrate_expr_certified(&ex("(x+1)/(x-1)^2"), "x").unwrap();
        result.certificate.verify().unwrap();

        let mut changed = result.certificate;
        changed.antiderivative = Expr::num(0);
        assert!(changed.verify().is_err(), "被篡改的原函数必须无法通过导数复核");
    }

    #[test]
    fn certified_integrator_rejects_transcendental_extension() {
        assert!(integrate_expr_certified(&ex("sin(x)"), "x").is_err());
        assert!(integrate_expr_certified(&ex("exp(x)"), "x").is_err());
    }

    #[test]
    fn candidate_cannot_introduce_an_extra_pole() {
        // The derivative identity simplifies to 1, but the candidate is
        // undefined at x=1 while the integrand is defined everywhere.
        let candidate = ex("x + 0/(x-1)");
        let error = verify_candidate(&ex("1"), &candidate, "x").unwrap_err();
        assert!(error.contains("定义域条件") || error.contains("额外极点"), "{error}");
    }

    #[test]
    fn candidate_cannot_introduce_an_extra_log_domain() {
        // ln(x)-ln(x) cancels algebraically, but the candidate still requires
        // x>0 and cannot serve as a primitive over the full real line.
        let candidate = ex("x + ln(x) - ln(x)");
        let error = verify_candidate(&ex("1"), &candidate, "x").unwrap_err();
        assert!(error.contains("定义域条件") || error.contains("额外极点"), "{error}");
    }

    #[test]
    fn integrates_quadratic_reciprocal() {
        let anti = integrate_rational(&[r(1)], &[r(1), r(0), r(1)], "x").unwrap();
        assert!(anti.to_string().contains("atan"));
    }

    #[test]
    fn integrates_mixed_linear_and_quadratic_factors() {
        for input in [
            "1/((x-1)*(x^2+1))",
            "(x+2)/((x-1)^2*(x^2+1))",
        ] {
            let result = integrate_expr_certified(&ex(input), "x").unwrap_or_else(|e| panic!("{input}: {e}"));
            result.certificate.verify().unwrap();
            assert!(result.antiderivative.to_string().contains("atan"));
        }
    }

    #[test]
    fn integrates_repeated_quadratic_factors() {
        for input in [
            "1/(x^2+1)^2",
            "x/(x^2+1)^3",
            "(x+1)/(x^2+1)^3",
            "1/((x-2)*(x^2+1)^2)",
            "1/(4*x^2+4*x+5)^2",
        ] {
            let result = integrate_expr_certified(&ex(input), "x").unwrap_or_else(|e| panic!("{input}: {e}"));
            result.certificate.verify().unwrap();
        }
    }

    #[test]
    fn factors_and_integrates_biquadratic_quartics() {
        for input in [
            "1/(x^4+5*x^2+4)",
            "x/(x^4+5*x^2+4)",
            "1/(x^4+5*x^2+4)^2",
        ] {
            let result = integrate_expr_certified(&ex(input), "x").unwrap_or_else(|e| panic!("{input}: {e}"));
            result.certificate.verify().unwrap();
        }
    }

    #[test]
    fn rejects_incomplete_or_unsupported_factorization() {
        let error = integrate_expr(&ex("1/(x^4+x+1)"), "x").unwrap_err();
        assert!(error.contains("分解") || error.contains("因子"), "{error}");
        let error = integrate_expr(&ex("1/(x^4+3*x^2+1)"), "x").unwrap_err();
        assert!(error.contains("分解") || error.contains("因子"), "{error}");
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
