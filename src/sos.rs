//! SOS（Sums-of-Squares）非负性证明。
//!
//! 判断一个多项式 p(x) 在给定定义域内是否恒非负 p(x) ≥ 0。
//!
//! 诚实性铁律（与全项目一致）：
//!   - 能给出严格平方和分解 → CERTIFIED（证书可独立复核）。
//!   - 不能给出分解 → UNKNOWN，绝不采样猜测"看起来非负"。
//!
//! 两条路径：
//!   1. `verify_sos_candidates`：接受候选平方多项式列表 {qᵢ}，精确展开 Σqᵢ²
//!      并逐项与 p 比对——这是"先验证后求解"的可审计路径（推荐主接口）。
//!   2. `sos_decompose_univariate`：对单变量（一元）偶数次多项式，用待定
//!     系数 + 精确线性代数（Gram 矩阵法）自动构造 SOS 分解。
//!
//! 所有算术都走多项式精确运算（有理系数），零浮点。

use crate::poly::{Mono, Poly, VarTable, VarKind};
use crate::rational::Rational;
use std::collections::{BTreeMap, BTreeSet};

/// Explicit resource bound for imported and automatically constructed certificates.
pub const MAX_GRAM_BASIS: usize = 64;

/// A general rational Gram certificate: p = basis^T gram basis.
/// Basis entries are ordinary monomials in the accompanying variable table.
/// The description is display-only; verification uses only basis and gram.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GramCertificate {
    pub basis: Vec<Mono>,
    pub gram: Vec<Vec<Rational>>,
    pub description: String,
}

fn ordinary_polynomial(p: &Poly, vt: &VarTable) -> Result<(), String> {
    if p.terms.len() > crate::poly::MAX_TERMS {
        return Err("SOS polynomial exceeds term budget".into());
    }
    for m in p.terms.keys() {
        ordinary_monomial(m, vt)?;
    }
    Ok(())
}

fn ordinary_monomial(m: &Mono, vt: &VarTable) -> Result<(), String> {
    if !m.exp.is_zero() || m.vars.len() > vt.len() {
        return Err("SOS requires ordinary monomials in the supplied variable table".into());
    }
    let mut degree = 0u32;
    for (i, &e) in m.vars.iter().enumerate() {
        degree = degree.checked_add(e).ok_or("SOS monomial degree overflow")?;
        if e != 0 && !matches!(vt.kinds[i], VarKind::Free(_)) {
            return Err("SOS only accepts ordinary free variables".into());
        }
    }
    if degree > crate::poly::MAX_DEGREE {
        return Err("SOS monomial exceeds degree budget".into());
    }
    Ok(())
}

/// Exact necessary-and-sufficient PSD test for a rational symmetric matrix.
/// Positive pivots use Schur complements. A zero pivot requires the remaining
/// row to vanish; otherwise a 2x2 principal minor is negative. This handles
/// singular PSD matrices without numeric tolerances or exponential minor tests.
pub(crate) fn verify_psd(gram: &[Vec<Rational>]) -> Result<(), String> {
    let n = gram.len();
    if n == 0 || n > MAX_GRAM_BASIS || gram.iter().any(|r| r.len() != n) {
        return Err("Gram matrix must be square with 1..=64 rows".into());
    }
    for i in 0..n {
        for j in 0..i {
            if gram[i][j] != gram[j][i] {
                return Err("Gram matrix is not symmetric".into());
            }
        }
    }
    let mut a = gram.to_vec();
    for k in 0..n {
        let pivot = a[k][k].clone();
        if pivot.is_neg() {
            return Err(format!("Gram matrix has negative Schur pivot {}", k));
        }
        if pivot.is_zero() {
            if (k + 1..n).any(|j| !a[k][j].is_zero()) {
                return Err(format!("Gram zero pivot {} has a nonzero row", k));
            }
            continue;
        }
        for i in k + 1..n {
            for j in i..n {
                let correction = &(&a[i][k] * &a[k][j]) / &pivot;
                let value = &a[i][j] - &correction;
                a[i][j] = value.clone();
                a[j][i] = value;
            }
        }
    }
    Ok(())
}

/// Independently reconstruct the polynomial and check exact positive
/// semidefiniteness. Works for multivariate and higher-degree certificates;
/// it does not assume that the automatic constructor produced the certificate.
pub fn verify_gram_certificate(
    p: &Poly,
    vt: &VarTable,
    certificate: &GramCertificate,
) -> Result<(), String> {
    ordinary_polynomial(p, vt)?;
    let n = certificate.basis.len();
    if n == 0 || n > MAX_GRAM_BASIS || certificate.gram.len() != n
        || certificate.gram.iter().any(|r| r.len() != n)
    {
        return Err("Gram basis and matrix dimensions do not match budget".into());
    }
    let mut seen = BTreeSet::new();
    for m in &certificate.basis {
        ordinary_monomial(m, vt)?;
        if !seen.insert(m.grow(vt.len())) {
            return Err("Gram basis contains duplicate monomials".into());
        }
    }
    let mut terms = BTreeMap::new();
    for i in 0..n {
        for j in 0..n {
            let c = &certificate.gram[i][j];
            if c.is_zero() { continue; }
            let left = certificate.basis[i].grow(vt.len());
            let right = certificate.basis[j].grow(vt.len());
            let mut product = Mono::one(vt.len());
            for k in 0..vt.len() {
                product.vars[k] = left.vars[k].checked_add(right.vars[k])
                    .ok_or("Gram basis product degree overflow")?;
            }
            ordinary_monomial(&product, vt)?;
            let entry = terms.entry(product).or_insert_with(Rational::zero);
            *entry = &*entry + c;
        }
    }
    terms.retain(|_, c| !c.is_zero());
    let reconstructed = Poly { terms };
    if !reconstructed.sub(p)?.is_zero() {
        return Err("Gram certificate polynomial coefficients do not match".into());
    }
    verify_psd(&certificate.gram)
}

/// Import a portable exact certificate. Schema:
/// {"basis":[[0,0],[1,0]],"gram":[["1/2","0"],["0","1"]]}.
/// Exponents are nonnegative JSON integers; coefficients are strings containing
/// integers or exact fractions. Decimal/floating coefficients are rejected.
pub fn verify_gram_json(p: &Poly, vt: &VarTable, input: &str) -> Result<GramCertificate, String> {
    use crate::json::Json;
    let root = crate::json::parse(input).map_err(|e| format!("invalid Gram JSON: {}", e))?;
    let basis_json = root.get("basis").and_then(Json::as_array)
        .ok_or("Gram JSON requires a basis array")?;
    if basis_json.is_empty() || basis_json.len() > MAX_GRAM_BASIS {
        return Err("Gram basis count is outside 1..=64".into());
    }
    let mut basis = Vec::with_capacity(basis_json.len());
    for (idx, item) in basis_json.iter().enumerate() {
        let exps = item.as_array().ok_or_else(|| format!("basis[{}] must be an exponent array", idx))?;
        if exps.len() > vt.len() { return Err(format!("basis[{}] exceeds variable count", idx)); }
        let mut mono = Mono::one(vt.len());
        for (var, exp) in exps.iter().enumerate() {
            let raw = match exp { Json::Num(s) => s, _ => return Err("basis exponents must be JSON integers".into()) };
            mono.vars[var] = raw.parse::<u32>().map_err(|_| "invalid nonnegative exponent")?;
        }
        basis.push(mono);
    }
    let rows = root.get("gram").and_then(Json::as_array)
        .ok_or("Gram JSON requires a gram matrix array")?;
    if rows.len() != basis.len() { return Err("Gram JSON row count differs from basis length".into()); }
    let mut gram = Vec::with_capacity(rows.len());
    for (i, row) in rows.iter().enumerate() {
        let cells = row.as_array().ok_or_else(|| format!("gram[{}] must be an array", i))?;
        if cells.len() != basis.len() { return Err(format!("gram[{}] is not square", i)); }
        let mut values = Vec::with_capacity(cells.len());
        for (j, cell) in cells.iter().enumerate() {
            let text = match cell {
                Json::Str(s) => s.as_str(),
                Json::Num(s) if !s.contains('.') && !s.contains('e') && !s.contains('E') => s.as_str(),
                _ => return Err(format!("gram[{}][{}] must be an exact integer/fraction string", i, j)),
            };
            values.push(Rational::from_dec_str(text)
                .ok_or_else(|| format!("invalid rational at gram[{}][{}]", i, j))?);
        }
        gram.push(values);
    }
    let description = describe_gram(&basis, &gram, vt);
    let certificate = GramCertificate { basis, gram, description };
    verify_gram_certificate(p, vt, &certificate)?;
    Ok(certificate)
}

/// Serialize a certificate in the portable schema accepted by the JSON importer.
pub fn gram_certificate_to_json(certificate: &GramCertificate) -> String {
    let basis = certificate.basis.iter().map(|m| {
        format!("[{}]", m.vars.iter().map(ToString::to_string).collect::<Vec<_>>().join(","))
    }).collect::<Vec<_>>().join(",");
    let gram = certificate.gram.iter().map(|row| {
        format!("[{}]", row.iter().map(|q| crate::json::quote(&q.to_string()))
            .collect::<Vec<_>>().join(","))
    }).collect::<Vec<_>>().join(",");
    format!(r#"{{"basis":[{}],"gram":[{}]}}"#, basis, gram)
}

fn describe_gram(basis: &[Mono], gram: &[Vec<Rational>], vt: &VarTable) -> String {
    let names = basis.iter().map(|m| {
        let mut terms = BTreeMap::new();
        terms.insert(m.clone(), Rational::one());
        Poly { terms }.to_string_with(vt, false)
    }).collect::<Vec<_>>().join(", ");
    let rows = gram.iter().map(|r| format!("[{}]", r.iter()
        .map(ToString::to_string).collect::<Vec<_>>().join(", ")))
        .collect::<Vec<_>>().join(", ");
    format!("exact Gram certificate: p=v^T Q v; v=[{}]; Q=[{}]; coefficients reconstructed and PSD checked by exact Schur complements", names, rows)
}

/// Construct a Gram matrix by deterministic exact completion of squares.
/// This is complete for ordinary multivariate quadratic polynomials. For higher
/// degrees it is a conservative heuristic, including many sparse perfect
/// squares and sums of monomial squares. Failure is not a nonnegativity test.
fn complete_squares(p: &Poly, vt: &VarTable) -> Result<GramCertificate, String> {
    let mut remaining = p.add(&Poly::zero())?.grow(vt.len());
    let mut squares: Vec<(Rational, Poly)> = Vec::new();
    let mut budget = MAX_GRAM_BASIS * MAX_GRAM_BASIS;
    while !remaining.is_zero() {
        if squares.len() >= MAX_GRAM_BASIS {
            return Err("SOS square count budget exhausted".into());
        }
        let (leading, weight) = remaining.terms.iter().next_back().unwrap();
        if !weight.is_pos() || leading.vars.iter().any(|e| e % 2 != 0) {
            return Err("Exact completion of squares did not find a certificate".into());
        }
        let root = Mono { vars: leading.vars.iter().map(|e| e / 2).collect(),
            exp: crate::poly::Angle::zero() };
        let weight = weight.clone();
        let source = remaining.clone();
        let mut q = Poly::zero();
        q.terms.insert(root.clone(), Rational::one());
        loop {
            if budget == 0 { return Err("SOS completion budget exhausted".into()); }
            budget -= 1;
            remaining = source.sub(&q.mul(&q)?.scale(&weight))?;
            let (m, c) = match remaining.terms.iter().next_back() {
                Some(term) => term,
                None => break,
            };
            if m.vars.iter().zip(&root.vars).any(|(a, b)| a < b) { break; }
            let next = Mono { vars: m.vars.iter().zip(&root.vars)
                .map(|(a, b)| a - b).collect(), exp: crate::poly::Angle::zero() };
            if next >= root || q.terms.contains_key(&next) { break; }
            let coefficient = c / &(&Rational::from_i64(2) * &weight);
            q.terms.insert(next, coefficient);
            if q.terms.len() > MAX_GRAM_BASIS {
                return Err("SOS square basis budget exhausted".into());
            }
        }
        squares.push((weight, q));
    }
    let mut monomials = BTreeSet::new();
    for (_, q) in &squares { monomials.extend(q.terms.keys().cloned()); }
    if monomials.len() > MAX_GRAM_BASIS { return Err("SOS Gram basis budget exhausted".into()); }
    if monomials.is_empty() { monomials.insert(Mono::one(vt.len())); }
    let basis: Vec<_> = monomials.into_iter().collect();
    let index: BTreeMap<_, _> = basis.iter().cloned().enumerate().map(|(i, m)| (m, i)).collect();
    let mut gram = vec![vec![Rational::zero(); basis.len()]; basis.len()];
    for (weight, q) in squares {
        for (m, c) in &q.terms {
            for (other, d) in &q.terms {
                let (i, j) = (index[m], index[other]);
                gram[i][j] = &gram[i][j] + &(&weight * &(c * d));
            }
        }
    }
    let description = describe_gram(&basis, &gram, vt);
    Ok(GramCertificate { basis, gram, description })
}

/// Bounded deterministic search over the one free Gram parameter for a binary
/// homogeneous quartic. With v=[x^2,xy,y^2], all entries except Q[1,1] are
/// fixed by the five polynomial coefficients. Every accepted matrix is still
/// checked by full coefficient reconstruction and the exact PSD verifier.
fn search_binary_homogeneous_quartic(
    p: &Poly,
    vt: &VarTable,
) -> Result<GramCertificate, String> {
    ordinary_polynomial(p, vt)?;
    let active: Vec<usize> = (0..vt.len()).filter(|&i| {
        p.terms.keys().any(|m| m.vars.get(i).copied().unwrap_or(0) != 0)
    }).collect();
    if active.len() != 2 { return Err("not a binary form".into()); }
    let (x, y) = (active[0], active[1]);
    let mut coeff = vec![Rational::zero(); 5];
    for (m, c) in &p.terms {
        let degree: u32 = m.vars.iter().sum();
        if degree != 4 { return Err("not a homogeneous quartic".into()); }
        for i in 0..vt.len() {
            if i != x && i != y && m.vars.get(i).copied().unwrap_or(0) != 0 {
                return Err("quartic has more than two variables".into());
            }
        }
        let ex = m.vars.get(x).copied().unwrap_or(0);
        let ey = m.vars.get(y).copied().unwrap_or(0);
        if ex + ey != 4 { return Err("quartic is not homogeneous in its active variables".into()); }
        coeff[(4 - ex) as usize] = c.clone();
    }
    let (a, b, c, d, e) = (
        coeff[0].clone(), coeff[1].clone(), coeff[2].clone(),
        coeff[3].clone(), coeff[4].clone(),
    );
    let two = Rational::from_i64(2);
    let half_b = &b / &two;
    let half_d = &d / &two;
    let mut scale = Rational::one();
    for q in [&a, &b, &c, &d, &e] { scale = &scale + &q.abs(); }

    // Parameter t=Q[1,1]. A bounded rational grid finds useful Gram matrices
    // while making the search cost and failure semantics explicit.
    for denominator in 1..=32i64 {
        for numerator in 0..=64i64 {
            let fraction = Rational::new(
                crate::bigint::BigInt::from_i64(numerator),
                crate::bigint::BigInt::from_i64(denominator),
            )?;
            let t = &scale * &fraction;
            let q02 = &(&c - &t) / &two;
            let basis = vec![
                monomial(vt.len(), &[(x, 2)]),
                monomial(vt.len(), &[(x, 1), (y, 1)]),
                monomial(vt.len(), &[(y, 2)]),
            ];
            let gram = vec![
                vec![a.clone(), half_b.clone(), q02.clone()],
                vec![half_b.clone(), t, half_d.clone()],
                vec![q02, half_d.clone(), e.clone()],
            ];
            let candidate = GramCertificate {
                description: String::new(), basis, gram,
            };
            if verify_gram_certificate(p, vt, &candidate).is_ok() {
                return Ok(GramCertificate {
                    description: describe_gram(&candidate.basis, &candidate.gram, vt),
                    ..candidate
                });
            }
        }
    }
    Err("binary quartic Gram parameter not found in bounded rational search".into())
}

fn monomial(nvars: usize, exponents: &[(usize, u32)]) -> Mono {
    let mut m = Mono::one(nvars);
    for &(var, degree) in exponents { m.vars[var] = degree; }
    m
}

/// General SOS entry point. Every result is checked by the same public verifier
/// used for imported certificates. Higher-degree search is not complete.
pub fn prove_nonneg(p: &Poly, vt: &VarTable) -> Result<GramCertificate, String> {
    ordinary_polynomial(p, vt)?;
    let candidate = match complete_squares(p, vt) {
        Ok(c) => c,
        Err(completion_error) => {
            if let Ok(c) = search_binary_homogeneous_quartic(p, vt) {
                c
            } else {
            // Keep the previous bounded quartic Gram search as a fallback.
                let old = prove_nonneg_univariate(p, vt).map_err(|_| completion_error)?;
                let u = Univariate::from_poly(p, vt)?;
                let basis: Vec<_> = (0..old.gram.len()).map(|degree| {
                    let mut m = Mono::one(vt.len());
                    if degree != 0 { m.vars[u.var_id] = degree as u32; }
                    m
                }).collect();
                let description = describe_gram(&basis, &old.gram, vt);
                GramCertificate { basis, gram: old.gram, description }
            }
        }
    };
    verify_gram_certificate(p, vt, &candidate)?;
    Ok(candidate)
}

/// 一元多项式（升幂系数表示 + 变量表）。用于 SOS 的专用轻量表示。
pub struct Univariate {
    pub var_id: crate::poly::VarId,
    pub nvars: usize,
    /// 升幂系数：coeffs[d] 是 x^d 的系数
    pub coeffs: Vec<Rational>,
}

impl Univariate {
    /// 从 Poly 提取单变量多项式。要求 p 只含一个自由变量、无 sin/cos/exp。
    pub fn from_poly(p: &Poly, vt: &VarTable) -> Result<Univariate, String> {
        // 只数实际出现在 p 中的变量；VarTable 可能还含有已在差式中约掉的变量。
        let mut used = None;
        for m in p.terms.keys() {
            if !m.exp.is_zero() {
                return Err("含 exp 累加器，不是普通多项式".into());
            }
            for (i, &e) in m.vars.iter().enumerate() {
                if e == 0 { continue; }
                let kind = vt.kinds.get(i).ok_or("单项式变量维度超出变量表")?;
                if !matches!(kind, VarKind::Free(_)) {
                    return Err("SOS 暂不支持 sin/cos/ln/root/opaque 等非多项式变量".into());
                }
                if used.is_some() && used != Some(i) {
                    return Err("SOS 仅支持单变量多项式".into());
                }
                used = Some(i);
            }
        }
        // 常数多项式用 [1] 作为基；若变量表非空，沿用第一个自由变量的 ID。
        let var_id = used
            .or_else(|| vt.kinds.iter().position(|k| matches!(k, VarKind::Free(_))))
            .unwrap_or(0);

        // 收集最高次数
        let mut max_deg = 0usize;
        for m in p.terms.keys() {
            let d = m.vars.get(var_id).copied().unwrap_or(0) as usize;
            if d > max_deg {
                max_deg = d;
            }
            // 确认其他变量维度都为 0（单变量）
            for (i, &e) in m.vars.iter().enumerate() {
                if i != var_id && e != 0 {
                    return Err("含其他自由变量".into());
                }
            }
        }
        let nvars = vt.len().max(var_id + 1);
        let mut coeffs = vec![Rational::zero(); max_deg + 1];
        for (m, c) in p.terms.iter() {
            let d = m.vars.get(var_id).copied().unwrap_or(0) as usize;
            coeffs[d] = c.clone();
        }
        Ok(Univariate { var_id, nvars, coeffs })
    }

    pub fn degree(&self) -> usize {
        // 去掉前导零
        let mut d = self.coeffs.len();
        while d > 0 && self.coeffs[d - 1].is_zero() {
            d -= 1;
        }
        d.saturating_sub(1)
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(|c| c.is_zero())
    }

    /// 一元多项式在有理点求值（用于抽查一致性，非判定依据）
    pub fn eval(&self, x: &Rational) -> Rational {
        let mut acc = Rational::zero();
        let mut xp = Rational::one();
        for c in &self.coeffs {
            acc = &acc + &(&xp * c);
            xp = &xp * x;
        }
        acc
    }
}

/// **路径一：验证候选 SOS 分解**（主接口，可独立复核）。
///
/// 给定 p 与候选平方多项式列表 {qᵢ}（每个 qᵢ 也是 Poly），精确计算
/// Σqᵢ²，逐项与 p 比较。相等则返回 CERTIFIED 证书；否则 Err。
pub fn verify_sos_candidates(p: &Poly, qs: &[Poly]) -> Result<String, String> {
    let mut sum = Poly::zero();
    for q in qs {
        let sq = q.mul(q).map_err(|e| format!("平方展开失败：{}", e))?;
        sum = sum.add(&sq).map_err(|e| format!("求和失败：{}", e))?;
    }
    // 逐项精确比对 sum == p
    if sum.terms.len() != p.terms.len() {
        return Err("平方和与目标多项式项数不一致（不相等）".into());
    }
    for (m, c) in &p.terms {
        match sum.terms.get(m) {
            Some(c2) if c2 == c => {}
            Some(c2) => return Err(format!("单项式 {} 系数不符：{c} vs {c2}", mono_str(m))),
            None => return Err(format!("平方和缺少单项式 {}", mono_str(m))),
        }
    }
    for m in sum.terms.keys() {
        if !p.terms.contains_key(m) {
            return Err(format!("平方和多出单项式 {}", mono_str(m)));
        }
    }
    Ok(format!("精确验证：p = Σ qᵢ²（{} 个平方项），逐项系数相符", qs.len()))
}

/// Verify an exact univariate Gram certificate. For basis `v = [1, x, ..., x^d]`,
/// this checks both `p = vᵀQv` coefficient-by-coefficient and `Q ⪰ 0` by exact
/// principal minors. No floating point or numerical eigenvalue test is used.
pub fn verify_univariate_gram(
    p: &Poly,
    vt: &VarTable,
    gram: &[Vec<Rational>],
) -> Result<(), String> {
    let u = Univariate::from_poly(p, vt)?;
    if u.degree() % 2 != 0 {
        return Err("奇数次多项式不能由有限次数平方和表示".into());
    }
    let n = gram.len();
    if n == 0 || n > 3 || gram.iter().any(|row| row.len() != n) {
        return Err("Gram 矩阵必须为 1×1 至 3×3 方阵（最高支持四次）".into());
    }
    if n != u.degree() / 2 + 1 {
        return Err("Gram 矩阵维度与多项式次数不匹配".into());
    }
    for i in 0..n {
        for j in 0..n {
            if gram[i][j] != gram[j][i] {
                return Err("Gram 矩阵不是对称矩阵".into());
            }
        }
    }

    // vᵀQv coefficient matching; off-diagonal entries correctly contribute twice.
    let mut expected = vec![Rational::zero(); 2 * n - 1];
    for i in 0..n {
        for j in 0..n {
            expected[i + j] = &expected[i + j] + &gram[i][j];
        }
    }
    for i in 0..expected.len() {
        let actual = u.coeffs.get(i).cloned().unwrap_or_else(Rational::zero);
        if actual != expected[i] {
            return Err(format!("Gram 恒等式系数 x^{} 不匹配：多项式 {}，Gram {}", i, actual, expected[i]));
        }
    }

    // For symmetric matrices up to 3×3, nonnegative principal minors are an exact
    // necessary-and-sufficient PSD criterion (including singular boundary cases).
    for i in 0..n {
        if gram[i][i].is_neg() {
            return Err(format!("Gram 矩阵主子式 {} 为负", i));
        }
    }
    for i in 0..n {
        for j in (i + 1)..n {
            let minor = &(&gram[i][i] * &gram[j][j]) - &(&gram[i][j] * &gram[j][i]);
            if minor.is_neg() {
                return Err(format!("Gram 矩阵二阶主子式 ({},{}) 为负", i, j));
            }
        }
    }
    if n == 3 && determinant3(gram).is_neg() {
        return Err("Gram 矩阵三阶主子式为负".into());
    }
    Ok(())
}

fn determinant3(m: &[Vec<Rational>]) -> Rational {
    let a = &m[0][0];
    let b = &m[0][1];
    let c = &m[0][2];
    let d = &m[1][0];
    let e = &m[1][1];
    let f = &m[1][2];
    let g = &m[2][0];
    let h = &m[2][1];
    let i = &m[2][2];
    let ei_fh = &(e * i) - &(f * h);
    let di_fg = &(d * i) - &(f * g);
    let dh_eg = &(d * h) - &(e * g);
    let aei = a * &ei_fh;
    let bdi = b * &di_fg;
    let cdh = c * &dh_eg;
    &(&aei - &bdi) + &cdh
}

/// Construct a small exact Gram certificate for a globally nonnegative univariate
/// polynomial. Quadratics are complete; quartics use a deterministic rational search
/// over the one free Gram parameter. Failure means only “not found in this search”.
fn construct_univariate_gram(u: &Univariate) -> Result<Vec<Vec<Rational>>, String> {
    let degree = u.degree();
    if degree % 2 != 0 {
        return Err("奇数次多项式不可能全局非负".into());
    }
    let half = degree / 2;
    if half > 2 {
        return Err("自动 Gram 构造目前支持最高四次".into());
    }
    if half == 0 {
        let g = vec![vec![u.coeffs[0].clone()]];
        if g[0][0].is_neg() {
            return Err("常数多项式为负".into());
        }
        return Ok(g);
    }
    if half == 1 {
        let a = u.coeffs[2].clone();
        let b = u.coeffs[1].clone();
        let c = u.coeffs[0].clone();
        let two = Rational::from_i64(2);
        let off = &b / &two;
        let det = &(&a * &c) - &(&off * &off);
        if a.is_neg() || c.is_neg() || det.is_neg() {
            return Err("二次多项式的精确 Gram 矩阵不是半正定".into());
        }
        return Ok(vec![vec![c, off.clone()], vec![off, a]]);
    }

    let c0 = u.coeffs[0].clone();
    let c1 = u.coeffs[1].clone();
    let c2 = u.coeffs[2].clone();
    let c3 = u.coeffs[3].clone();
    let c4 = u.coeffs[4].clone();
    if c0.is_neg() || c4.is_neg() {
        return Err("四次项或常数项为负，不能是全局 SOS".into());
    }
    let two = Rational::from_i64(2);
    let half_c1 = &c1 / &two;
    let half_c3 = &c3 / &two;

    // Q02=t is the free entry. Search only exact rationals; all accepted candidates
    // are checked by verify_univariate_gram, so this can never certify a false SOS.
    let mut scale = Rational::one();
    for coeff in [&c0, &c1, &c2, &c3, &c4] {
        let abs = if coeff.is_neg() { -coeff.clone() } else { coeff.clone() };
        scale = &scale + &abs;
    }
    for denominator in 1..=16i64 {
        for numerator in -32..=32i64 {
            let factor = Rational::new(
                crate::bigint::BigInt::from_i64(numerator),
                crate::bigint::BigInt::from_i64(denominator),
            )
            .expect("nonzero denominator");
            let t = &scale * &factor;
            let q11 = &c2 - &(&two * &t);
            let q = vec![
                vec![c0.clone(), half_c1.clone(), t.clone()],
                vec![half_c1.clone(), q11, half_c3.clone()],
                vec![t, half_c3.clone(), c4.clone()],
            ];
            if verify_gram_coefficients_and_psd(u, &q).is_ok() {
                return Ok(q);
            }
        }
    }
    Err("四次多项式在有限精确 Gram 搜索中未找到证书".into())
}

fn verify_gram_coefficients_and_psd(u: &Univariate, gram: &[Vec<Rational>]) -> Result<(), String> {
    let n = gram.len();
    if n == 0 || gram.iter().any(|row| row.len() != n) {
        return Err("Gram 矩阵非方阵".into());
    }
    let mut expected = vec![Rational::zero(); 2 * n - 1];
    for i in 0..n {
        for j in 0..n {
            expected[i + j] = &expected[i + j] + &gram[i][j];
        }
    }
    for i in 0..expected.len() {
        if expected[i] != u.coeffs.get(i).cloned().unwrap_or_else(Rational::zero) {
            return Err("Gram 恒等式系数不匹配".into());
        }
    }
    for i in 0..n {
        if gram[i][i].is_neg() {
            return Err("Gram 对角主子式为负".into());
        }
        for j in (i + 1)..n {
            let minor = &(&gram[i][i] * &gram[j][j]) - &(&gram[i][j] * &gram[j][i]);
            if minor.is_neg() {
                return Err("Gram 二阶主子式为负".into());
            }
        }
    }
    if n == 3 && determinant3(gram).is_neg() {
        return Err("Gram 三阶主子式为负".into());
    }
    Ok(())
}

fn mono_str(m: &crate::poly::Mono) -> String {
    format!("{:?}", m.vars)
}

/// **路径二：单变量自动 SOS 分解**（Gram 矩阵法）。
///
/// 对一元非负候选多项式 p（须为偶次、首项系数非负），尝试构造分解
/// p(x) = v(x)ᵀ G v(x)，其中 v 为单项式基 [1, x, ..., x^d]，G ⪰ 0。
///
/// 这里采用**精确待定系数法**：
///   设 p 的次数 = 2d，基 v = [1, x, ..., x^d]（长度 d+1）。
///   G 是对称 (d+1)×(d+1) 矩阵，p 的每个系数给出一个关于 G 的线性方程。
///   我们解出**对角** SOS（更强的 G 为某一族），并对 d≤2 的简单情形
///   构造精确分解。超纲则返回 None（诚实 UNKNOWN）。
pub fn sos_decompose_univariate(p: &Poly, vt: &VarTable) -> Result<Vec<Poly>, String> {
    let u = Univariate::from_poly(p, vt)?;
    let deg = u.degree();

    if u.is_zero() {
        return Ok(vec![Poly::zero()]); // 0 = 0²
    }
    if deg % 2 != 0 {
        return Err("奇数次多项式不可能全局非负可 SOS（含 x→±∞ 两侧符号相反）".into());
    }
    let d = deg / 2;

    // 常数项必须非负
    if u.coeffs[0].is_neg() {
        return Err("常数项为负，不可能为非负多项式".into());
    }

    // 仅对 d ≤ 2（次数 ≤ 4）支持自动构造，更大交给候选验证路径
    if d > 2 {
        return Err("自动分解暂支持次数 ≤ 4，更高次请走候选验证（verify_sos_candidates）".into());
    }

    // 用待定系数解对角平方和：p(x) = Σ_k (a_k x^k + b_k x^{k-1} + ...)²
    // 我们实现一个更通用的：对 d=1 (二次)，d=2 (四次) 显式构造。
    // 通用做法：令每个平方项是一次多项式的平方（d=1）或二次多项式平方（d=2），
    // 解线性方程组。这里用简单可靠的特例 + 精确验证兜底。

    // 通用待定系数：尝试 p = Σ_{i=1}^{d+1} (Σ_{j=0}^{d} g_{ij} x^j)²
    // 直接转成 Gram 矩阵。为保持 TCB 可控，这里实现 d=1 和 d=2 的显式公式。
    let mut qs: Vec<Poly> = Vec::new();

    if d == 1 {
        // p(x) = a x² + b x + c，a>0 且判别式 ≤ 0 时可按完全平方分解
        let a = u.coeffs[2].clone();
        let b = u.coeffs[1].clone();
        let c = u.coeffs[0].clone();
        if a.is_neg() {
            return Err("二次项系数为负，x→±∞ 时趋近 -∞，非全局非负".into());
        }
        // 判别式 Δ = b² - 4ac；非负多项式要求 Δ ≤ 0
        let four_ac = Rational::from_i64(4) * &a * &c;
        let disc = (&b * &b) - &four_ac;
        if disc.is_pos() {
            return Err("判别式 > 0，多项式有变号区间，非全局非负".into());
        }
        // p = a(x + b/(2a))² + (c - b²/(4a))
        // 要求 a 与剩余常数项均为有理完全平方，否则返回候选验证
        let const_term = &c - &((&b * &b) / &(Rational::from_i64(4) * &a));
        let (ra, rconst) = match (rational_sqrt(&a), rational_sqrt(&const_term)) {
            (Some(ra), Some(rconst)) => (ra, rconst),
            _ => {
                return Err("系数非有理完全平方，无法精确分解；请用候选验证".into());
            }
        };
        // q1 = ra * x + b/(2 ra)
        let b_over_2ra = &b / &(Rational::from_i64(2) * &ra);
        let q1 = poly_linear(&u, &ra, &b_over_2ra);
        qs.push(q1);
        if !rconst.is_zero() {
            qs.push(Poly::constant(rconst, u.nvars));
        }
    } else if d == 2 {
        // 四次多项式：p(x) = A x⁴ + B x³ + C x² + D x + E
        // 尝试 p = (a x² + b x + c)² 的完全平方情形（B,C,D 满足特定关系）
        let aa = u.coeffs[4].clone();
        let bb = u.coeffs[3].clone();
        let cc = u.coeffs[2].clone();
        let dd = u.coeffs[1].clone();
        let ee = u.coeffs[0].clone();
        if aa.is_neg() {
            return Err("四次项系数为负，非全局非负".into());
        }
        // 完全平方分解：a²=A, 2ab=B, b²+2ac=C, 2bc=D, c²=E
        let (a, c) = match (rational_sqrt(&aa), rational_sqrt(&ee)) {
            (Some(a), Some(c)) => (a, c),
            _ => return Err("A 或 E 非完全平方，无法完全平方分解；请用候选验证".into()),
        };
        // 验证 b = B/(2a) 与 c 满足 2bc = D
        let two_aa = Rational::from_i64(2) * &a;
        if two_aa.is_zero() {
            return Err("a=0 非法".into());
        }
        let b_expected = &bb / &two_aa;
        let check_c = Rational::from_i64(2) * &b_expected * &c;
        let check_mid = (&b_expected * &b_expected) + (Rational::from_i64(2) * &a * &c);
        if check_c != dd || check_mid != cc {
            return Err("四次多项式非完全平方，请用候选验证".into());
        }
        // q = a x² + b x + c
        qs.push(poly_quadratic(&u, &a, &b_expected, &c));
    }

    // 兜底：验证构造结果确实等于 p
    verify_sos_candidates(p, &qs)?;
    Ok(qs)
}

/// 构造 Poly：m * x + b（单变量线性）
fn poly_linear(u: &Univariate, m: &Rational, b: &Rational) -> Poly {
    let mut t = btree_map_new();
    // x 项
    let mut mono = crate::poly::Mono::one(u.nvars);
    mono.vars[u.var_id] = 1;
    t.insert(mono, m.clone());
    // 常数项
    t.insert(crate::poly::Mono::one(u.nvars), b.clone());
    Poly { terms: t }
}

fn btree_map_new() -> std::collections::BTreeMap<crate::poly::Mono, Rational> {
    std::collections::BTreeMap::new()
}

/// 构造 Poly：a x² + b x + c
fn poly_quadratic(u: &Univariate, a: &Rational, b: &Rational, c: &Rational) -> Poly {
    let mut t = btree_map_new();
    let mut m2 = crate::poly::Mono::one(u.nvars);
    m2.vars[u.var_id] = 2;
    t.insert(m2, a.clone());
    let mut m1 = crate::poly::Mono::one(u.nvars);
    m1.vars[u.var_id] = 1;
    t.insert(m1, b.clone());
    t.insert(crate::poly::Mono::one(u.nvars), c.clone());
    Poly { terms: t }
}

/// 有理数是否是完全平方（返回其平方根；非完全平方返回 None）
fn rational_sqrt(q: &Rational) -> Option<Rational> {
    if q.is_neg() {
        return None;
    }
    if q.num.is_perfect_square() && q.den.is_perfect_square() {
        let n = Rational::new(q.num.isqrt(), q.den.isqrt()).ok()?;
        return Some(n);
    }
    None
}

/// 可复核的精确 Gram 矩阵证书。
///
/// `gram` 证明 `p = vᵀQv`，其中 `v=[1,x,...]`；复核器必须同时检查
/// 系数恒等式和 Q 的半正定性。这里保存 Gram 矩阵而不是强行 Cholesky
/// 成有理系数平方项，因为后者可能需要无理系数。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SosCertificate {
    /// Gram 矩阵的精确有理数表示；这是证书的实际载荷。
    pub gram: Vec<Vec<Rational>>,
    /// 矩阵阶数。保留此兼容字段供现有调用方显示。
    pub num_squares: usize,
    /// 可写入审计记录的说明。
    pub description: String,
}

/// 顶层入口：对一元多项式做全局非负性判断。
///
/// 返回：
///   - Ok(SosCertificate)：已得到可复核的精确 Gram 证书 → CERTIFIED
///   - Err(原因)：无法证明非负（可能非负但方法不支持，或确实变号）→ 诚实 UNKNOWN
pub fn prove_nonneg_univariate(p: &Poly, vt: &VarTable) -> Result<SosCertificate, String> {
    let u = Univariate::from_poly(p, vt)?;
    let gram = construct_univariate_gram(&u)?;
    verify_univariate_gram(p, vt, &gram)?;
    let matrix = gram.iter()
        .map(|row| format!("[{}]", row.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")))
        .collect::<Vec<_>>()
        .join(", ");
    let coefficients = u.coeffs.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", " );
    let variable = vt.kinds.get(u.var_id).map(|_| vt.name(u.var_id));
    let basis = match (u.degree(), variable) {
        (0, _) => "v=[1]".to_string(),
        (degree, Some(name)) => format!("v=[1,{},…,{}^{}]", name, name, degree / 2),
        (degree, None) => format!("v=[1,x,…,x^{}]", degree / 2),
    };
    let desc = format!(
        "精确 Gram 证书：p=vᵀQv，{}；p 的升幂有理系数为 [{}]；Q 为 {}×{} 对称半正定矩阵；系数恒等式与全部主子式已用有理数精确复核。Q=[{}]",
        basis, coefficients, gram.len(), gram.len(), matrix
    );
    Ok(SosCertificate {
        num_squares: gram.len(),
        gram,
        description: desc,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly_from(s: &str) -> (Poly, VarTable) {
        let p = crate::parser::parse(&format!("{} = 0", s)).unwrap().claim.lhs;
        let mut lw = crate::normalize::Lowerer::new();
        let rf = lw.lower(&p).unwrap();
        (rf.num.clone(), lw.vt)
    }

    #[test]
    fn sos_verify_identity_square() {
        // p = (x+1)² 的候选分解 q = x+1
        let (p, vt) = poly_from("(x+1)^2");
        let xid = {
            let mut i = None;
            for (k, kind) in vt.kinds.iter().enumerate() {
                if let VarKind::Free(_) = kind { i = Some(k); }
            }
            i.unwrap()
        };
        // 构造 q = x + 1
        let mut t = btree_map_new();
        let mut m1 = crate::poly::Mono::one(vt.len());
        m1.vars[xid] = 1;
        t.insert(m1, Rational::one());
        t.insert(crate::poly::Mono::one(vt.len()), Rational::one());
        let q = Poly { terms: t };
        let cert = verify_sos_candidates(&p, &[q]).unwrap();
        assert!(cert.contains("精确验证"));
    }

    #[test]
    fn sos_description_uses_actual_variable_name() {
        let (p, vt) = poly_from("(y+1)^2");
        let cert = prove_nonneg_univariate(&p, &vt).unwrap();
        assert!(cert.description.contains("v=[1,y,…,y^1]"));
        assert!(!cert.description.contains("v=[1,x"));
    }

    #[test]
    fn sos_auto_decompose_quadratic() {
        // p = x² - 2x + 1 = (x-1)² 是完全平方（有理）
        let (p, vt) = poly_from("x^2 - 2*x + 1");
        let qs = sos_decompose_univariate(&p, &vt).unwrap();
        assert!(!qs.is_empty());
        verify_sos_candidates(&p, &qs).unwrap();
    }

    #[test]
    fn exact_gram_proves_quadratic_without_rational_square_roots() {
        // 2x²+1 ≥ 0；有理平方分解路径需要 √2，但 Gram 证书可直接精确验证。
        let (p, vt) = poly_from("2*x^2 + 1");
        let cert = prove_nonneg_univariate(&p, &vt).unwrap();
        assert_eq!(cert.gram, vec![
            vec![Rational::one(), Rational::zero()],
            vec![Rational::zero(), Rational::from_i64(2)],
        ]);
        verify_univariate_gram(&p, &vt, &cert.gram).unwrap();
    }

    #[test]
    fn exact_gram_proves_non_square_quartic() {
        // x⁴+2x²+2=(x²)²+(x)²+1²，且能由精确 Gram 矩阵认证。
        let (p, vt) = poly_from("x^4 + 2*x^2 + 2");
        let cert = prove_nonneg_univariate(&p, &vt).unwrap();
        assert_eq!(cert.gram.len(), 3);
        assert!(cert.description.contains("精确 Gram 证书"));
        verify_univariate_gram(&p, &vt, &cert.gram).unwrap();
    }

    #[test]
    fn exact_gram_handles_constants_without_a_free_variable() {
        let (p, vt) = poly_from("2");
        let cert = prove_nonneg_univariate(&p, &vt).unwrap();
        assert_eq!(cert.gram, vec![vec![Rational::from_i64(2)]]);
        let (negative, vt) = poly_from("-1");
        assert!(prove_nonneg_univariate(&negative, &vt).is_err());
    }

    #[test]
    fn exact_gram_rejects_coefficient_matching_indefinite_witness() {
        // 此矩阵展开仍等于目标多项式，但不是半正定，不能构成 SOS 证书。
        let (p, vt) = poly_from("x^4 + 2*x^2 + 2");
        let gram = vec![
            vec![Rational::from_i64(2), Rational::zero(), Rational::from_i64(2)],
            vec![Rational::zero(), Rational::from_i64(-2), Rational::zero()],
            vec![Rational::from_i64(2), Rational::zero(), Rational::one()],
        ];
        assert!(verify_univariate_gram(&p, &vt, &gram).is_err());
    }

    #[test]
    fn sos_rejects_indefinite() {
        // p = x² - 1 在 x∈(-1,1) 为负，非全局非负
        let (p, vt) = poly_from("x^2 - 1");
        assert!(sos_decompose_univariate(&p, &vt).is_err());
    }

    #[test]
    fn sos_rejects_odd_degree() {
        // p = x 奇次，非全局非负
        let (p, vt) = poly_from("x");
        assert!(sos_decompose_univariate(&p, &vt).is_err());
    }

    #[test]
    fn rational_sqrt_perfect_and_non() {
        // 4 是完全平方，2 不是
        assert_eq!(rational_sqrt(&Rational::from_i64(4)), Some(Rational::from_i64(2)));
        assert_eq!(rational_sqrt(&Rational::from_i64(2)), None);
        assert_eq!(rational_sqrt(&Rational::from_i64(-4)), None);
        // 分数完全平方：9/16 = (3/4)²
        let q = Rational::new(crate::bigint::BigInt::from_i64(9), crate::bigint::BigInt::from_i64(16)).unwrap();
        assert_eq!(rational_sqrt(&q), Some(Rational::new(crate::bigint::BigInt::from_i64(3), crate::bigint::BigInt::from_i64(4)).unwrap()));
    }

    fn mono(vt: &VarTable, exps: &[u32]) -> Mono {
        let mut m = Mono::one(vt.len());
        for (i, e) in exps.iter().enumerate() { m.vars[i] = *e; }
        m
    }

    #[test]
    fn general_gram_verifies_multivariate_quadratic() {
        let (p, vt) = poly_from("x^2 + 2*x*y + y^2");
        let cert = GramCertificate {
            basis: vec![mono(&vt, &[0, 0]), mono(&vt, &[1, 0]), mono(&vt, &[0, 1])],
            gram: vec![
                vec![Rational::zero(), Rational::zero(), Rational::zero()],
                vec![Rational::zero(), Rational::one(), Rational::one()],
                vec![Rational::zero(), Rational::one(), Rational::one()],
            ],
            description: "test".into(),
        };
        verify_gram_certificate(&p, &vt, &cert).unwrap();
    }

    #[test]
    fn general_gram_accepts_singular_psd_matrix() {
        let (p, vt) = poly_from("(x+1)^2");
        let cert = GramCertificate {
            basis: vec![mono(&vt, &[0]), mono(&vt, &[1])],
            gram: vec![
                vec![Rational::one(), Rational::one()],
                vec![Rational::one(), Rational::one()],
            ],
            description: "test".into(),
        };
        verify_gram_certificate(&p, &vt, &cert).unwrap();
    }

    #[test]
    fn general_gram_rejects_indefinite_multivariate_witness() {
        let (p, vt) = poly_from("x^2 + y^2");
        let cert = GramCertificate {
            basis: vec![mono(&vt, &[1, 0]), mono(&vt, &[0, 1])],
            gram: vec![
                vec![Rational::from_i64(-1), Rational::zero()],
                vec![Rational::zero(), Rational::from_i64(-1)],
            ],
            description: "test".into(),
        };
        assert!(verify_gram_certificate(&p, &vt, &cert).is_err());
    }

    #[test]
    fn general_constructor_handles_multivariate_square() {
        let (p, vt) = poly_from("x^2 + 2*x*y + y^2");
        let cert = prove_nonneg(&p, &vt).unwrap();
        verify_gram_certificate(&p, &vt, &cert).unwrap();
    }

    #[test]
    fn binary_quartic_gram_search_finds_certificate_after_square_completion_stalls() {
        // This positive-definite form has a rational Gram witness, but greedy
        // completion leaves an odd xy^3 term after its first square. The
        // bounded one-parameter Gram search should recover the full witness.
        let (p, vt) = poly_from("2*x^4 + 2*x^3*y + 2*x^2*y^2 + 2*x*y^3 + 2*y^4");
        assert!(complete_squares(&p, &vt).is_err());

        let cert = prove_nonneg(&p, &vt).unwrap();
        assert_eq!(cert.basis.len(), 3);
        assert_eq!(cert.gram[0][0], Rational::from_i64(2));
        assert!(cert.gram[1][1].is_pos());
        assert_eq!(cert.gram[2][2], Rational::from_i64(2));
        verify_gram_certificate(&p, &vt, &cert).unwrap();
    }

    #[test]
    fn binary_quartic_gram_search_rejects_negative_form() {
        let (p, vt) = poly_from("x^4 - 3*x^2*y^2 + y^4");
        assert!(prove_nonneg(&p, &vt).is_err());
    }

    #[test]
    fn gram_json_import_is_exact_and_round_trips() {
        let (p, vt) = poly_from("x^2 + 2*x*y + y^2");
        let cert = prove_nonneg(&p, &vt).unwrap();
        let json = gram_certificate_to_json(&cert);
        let imported = verify_gram_json(&p, &vt, &json).unwrap();
        assert_eq!(imported.basis, cert.basis);
        assert_eq!(imported.gram, cert.gram);
    }

    #[test]
    fn gram_json_rejects_float_coefficients_and_bad_identity() {
        let (p, vt) = poly_from("x^2");
        assert!(verify_gram_json(&p, &vt,
            r#"{"basis":[[1]],"gram":[[0.5]]}"#).is_err());
        assert!(verify_gram_json(&p, &vt,
            r#"{"basis":[[0],[1]],"gram":[["1","0"],["0","1"]]}"#).is_err());
    }
}
