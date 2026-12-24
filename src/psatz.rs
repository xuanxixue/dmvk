//! 带约束的 Positivstellensatz（正命题定理）证书验证与 Lean 4 独立内核证明导出。
//!
//! 解决 DMVK 原有 `sos` 只能处理「无约束普通多项式单 Gram 块」的边界缺口：
//!   - 命题可携带 `where` 不等式约束（`>=`, `<=`, `>`, `<`）与等式约束（`=`）。
//!   - 证书为多块结构：
//!       P = Σ_b (Π_{j ∈ b.mult} g_j) · (v_bᵀ G_b v_b) + Σ_k H_k · E_k
//!     其中 `g_j ≥ 0` 是非负约束的多项式形式，`E_k = 0` 是等式约束的多项式形式，
//!     `G_b` 是精确有理半正定 Gram 矩阵，`H_k` 是自由符号的精确有理多项式。
//!
//! 诚实性铁律（与全项目一致）：
//!   - `check` 全部使用 `Rational` / `Poly` 精确有理运算与精确 Schur 补 PSD 检验，零浮点。
//!   - `mult` 只能引用非负不等式约束的下标（绝不把等式约束或无符号约束当作非负乘子）。
//!   - `prove_lean` 不直接让 Lean 证矩阵 PSD，而是将每个已验证的 Gram 矩阵用精确
//!     有理对称高斯消元（LDLᵀ，带对角主元置换）展开为正有理权重平方和 `Σ d_k q_k²`，
//!     再在 Lean 中通过 `ring` 恒等式与 `mul_nonneg`/`add_nonneg`/`sq_nonneg` 显式证明项
//!     完成推导，最后由 Lean 内核独立检查且确认 `#print axioms` 不含 `sorryAx`。

use crate::ast::{Claim, Rel};
use crate::json::{self, Json};
use crate::normalize::Lowerer;
use crate::poly::{Mono, Poly, VarKind, VarTable};
use crate::rational::Rational;
use crate::sos::verify_psd;
use std::collections::{BTreeMap, BTreeSet};

/// 单证书最大 Gram 块数与等式乘子项数预算。
pub const MAX_PSATZ_ITEMS: usize = 256;

#[derive(Clone, Debug)]
pub struct PsatzBlock {
    /// 原 `where` 约束列表中的下标，表示这些非负约束对应多项式的乘积作为该块的乘子。
    pub mult: Vec<usize>,
    pub basis: Vec<Mono>,
    pub gram: Vec<Vec<Rational>>,
}

#[derive(Clone, Debug)]
pub struct EqMult {
    /// 原 `where` 约束列表中 `=` 约束的下标。
    pub constraint: usize,
    pub poly: Poly,
}

#[derive(Clone, Debug)]
pub struct PsatzCertificate {
    pub blocks: Vec<PsatzBlock>,
    pub eq_mults: Vec<EqMult>,
    pub description: String,
}

/// 经过精确下降的目标多项式与约束多项式集合。
pub struct PolyProblem {
    pub target: Poly,
    /// 非负约束多项式：原约束下标 -> (g_j 满足 g_j >= 0, g_j_poly)
    pub nonneg: BTreeMap<usize, Poly>,
    /// 等式约束多项式：原约束下标 -> E（满足 E = 0）
    pub eqs: BTreeMap<usize, Poly>,
    pub vt: VarTable,
}

fn check_ordinary(p: &Poly, vt: &VarTable, what: &str) -> Result<(), String> {
    if p.terms.len() > crate::poly::MAX_TERMS {
        return Err(format!("{} 项数超出预算", what));
    }
    for m in p.terms.keys() {
        if !m.exp.is_zero() || m.vars.len() > vt.len() {
            return Err(format!("{} 含非普通指数项，Positivstellensatz 仅支持普通多项式", what));
        }
        for (i, &e) in m.vars.iter().enumerate() {
            if e != 0 && !matches!(vt.kinds.get(i), Some(VarKind::Free(_))) {
                return Err(format!("{} 含 sin/cos/ln/root 等非自由变量，暂不支持", what));
            }
        }
    }
    Ok(())
}

fn lower_as_poly(lw: &mut Lowerer, e: &crate::ast::Expr, what: &str) -> Result<Poly, String> {
    let rf = lw.lower(e).map_err(|err| format!("{} 下降失败：{}", what, err))?;
    let den = rf
        .den
        .as_constant()
        .ok_or_else(|| format!("{} 含非常数分母，请先通分为普通多项式", what))?;
    if den.is_zero() {
        return Err(format!("{} 分母常数为零", what));
    }
    let inv = den.recip()?;
    let out = rf.num.scale(&inv);
    check_ordinary(&out, &lw.vt, what)?;
    Ok(out)
}

/// 将 `claim` 下降为 `P >= 0`（目标多项式 P）及非负约束 `g_j >= 0`、等式约束 `E_k = 0`。
pub fn prepare_problem(claim: &Claim) -> Result<PolyProblem, String> {
    let mut lw = Lowerer::new();
    let lhs = lower_as_poly(&mut lw, &claim.lhs, "命题左式")?;
    let rhs = lower_as_poly(&mut lw, &claim.rhs, "命题右式")?;
    let target = match claim.rel {
        Rel::Ge => lhs.sub(&rhs)?,
        Rel::Le => rhs.sub(&lhs)?,
        _ => return Err("Positivstellensatz 目标关系只接受 >= 或 <=".into()),
    };

    let mut nonneg = BTreeMap::new();
    let mut eqs = BTreeMap::new();
    for (idx, c) in claim.constraints.iter().enumerate() {
        let cl = lower_as_poly(&mut lw, &c.lhs, &format!("约束[{}]左式", idx))?;
        let cr = lower_as_poly(&mut lw, &c.rhs, &format!("约束[{}]右式", idx))?;
        match c.rel {
            Rel::Ge | Rel::Gt => {
                nonneg.insert(idx, cl.sub(&cr)?);
            }
            Rel::Le | Rel::Lt => {
                nonneg.insert(idx, cr.sub(&cl)?);
            }
            Rel::Eq => {
                eqs.insert(idx, cl.sub(&cr)?);
            }
            Rel::Ne => {
                return Err(format!("约束[{}]为 !=，开集约束不属于闭半代数集，不支持", idx));
            }
        }
    }
    check_ordinary(&target, &lw.vt, "目标多项式")?;
    Ok(PolyProblem { target, nonneg, eqs, vt: lw.vt })
}

fn parse_rational_cell(v: &Json, ctx: &str) -> Result<Rational, String> {
    let text = match v {
        Json::Str(s) => s.as_str(),
        Json::Num(s) if !s.contains('.') && !s.contains('e') && !s.contains('E') => s.as_str(),
        _ => return Err(format!("{} 必须为精确整数或分数字符串，拒绝浮点数", ctx)),
    };
    Rational::from_dec_str(text).ok_or_else(|| format!("{} 不是合法有理数：{}", ctx, text))
}

fn parse_exps(item: &Json, nvars: usize, ctx: &str) -> Result<Vec<u32>, String> {
    let arr = item.as_array().ok_or_else(|| format!("{} 必须是指数数组", ctx))?;
    if arr.len() > nvars {
        return Err(format!("{} 指数长度超出变量数 {}", ctx, nvars));
    }
    let mut exps = Vec::with_capacity(arr.len());
    for e in arr {
        let s = match e {
            Json::Num(s) => s,
            _ => return Err(format!("{} 指数必须为整数", ctx)),
        };
        exps.push(s.parse::<u32>().map_err(|_| format!("{} 含非法非负指数 {}", ctx, s))?);
    }
    Ok(exps)
}

/// 解析 `psatz-v1` JSON 并做完整精确有理验证。
pub fn verify_psatz_json(prob: &PolyProblem, input: &str) -> Result<PsatzCertificate, String> {
    let root = json::parse(input).map_err(|e| format!("证书 JSON 解析失败：{}", e))?;
    if let Some(schema) = root.get("schema").and_then(Json::as_str) {
        if schema != "psatz-v1" {
            return Err(format!("不支持的证书 schema：{}", schema));
        }
    }
    let nvars = prob.vt.len().max(1);
    // 可选 "vars" 字段：自描述 basis / eq_mults.exp 中每一维对应的变量名，
    // 映射到内部 VarTable 槽位（内部槽位取决于变量在命题表达式中首次出现的顺序，不能盲猜）。
    let var_perm: Option<Vec<usize>> = match root.get("vars") {
        None => None,
        Some(Json::Arr(items)) => {
            if items.len() != prob.vt.len() {
                return Err(format!("证书 vars 长度 {} 与命题变量维度数 {} 不一致", items.len(), prob.vt.len()));
            }
            let mut perm = Vec::with_capacity(items.len());
            let mut used = BTreeSet::new();
            for (pos, it) in items.iter().enumerate() {
                let name = it.as_str().ok_or_else(|| format!("证书 vars[{}] 必须为字符串变量名", pos))?;
                let mut found = None;
                for (vi, vk) in prob.vt.kinds.iter().enumerate() {
                    if matches!(vk, crate::poly::VarKind::Free(n) if n == name) {
                        found = Some(vi);
                        break;
                    }
                }
                let vi = found.ok_or_else(|| format!("证书 vars[{}] 的变量名 {:?} 不在命题自由变量中", pos, name))?;
                if !used.insert(vi) {
                    return Err(format!("证书 vars 中变量名 {:?} 重复", name));
                }
                perm.push(vi);
            }
            Some(perm)
        }
        Some(_) => return Err("证书 vars 字段必须为字符串数组".into()),
    };
    let blocks_j = root.get("blocks").and_then(Json::as_array)
        .ok_or("证书缺少 blocks 数组")?;
    let eq_j = root.get("eq_mults").and_then(Json::as_array)
        .ok_or("证书缺少 eq_mults 数组")?;
    if blocks_j.is_empty() && eq_j.is_empty() {
        return Err("证书至少包含一个 SOS 块或等式乘子".into());
    }
    if blocks_j.len() > MAX_PSATZ_ITEMS || eq_j.len() > MAX_PSATZ_ITEMS {
        return Err("证书块数或等式乘子数超出预算".into());
    }

    let mut total = Poly::zero();
    let mut blocks = Vec::with_capacity(blocks_j.len());
    for (bi, bj) in blocks_j.iter().enumerate() {
        let mult_j = bj.get("mult").and_then(Json::as_array)
            .ok_or_else(|| format!("blocks[{}].mult 必须为数组", bi))?;
        if mult_j.len() > 64 {
            return Err(format!("blocks[{}].mult 乘子个数超出预算", bi));
        }
        let mut mult: Vec<usize> = Vec::with_capacity(mult_j.len());
        let mut mult_poly = Poly::one(nvars);
        for m in mult_j {
            let idx = match m {
                Json::Num(s) => s.parse::<usize>().map_err(|_| format!("blocks[{}].mult 含非整数下标", bi))?,
                _ => return Err(format!("blocks[{}].mult 元素必须为整数下标", bi)),
            };
            let g = prob.nonneg.get(&idx).ok_or_else(|| {
                format!("blocks[{}].mult 引用了下标 {}，但它不是 >=/<=/>/< 型非负约束（或越界）", bi, idx)
            })?;
            mult.push(idx);
            mult_poly = mult_poly.mul(g)?;
        }

        let basis_j = bj.get("basis").and_then(Json::as_array)
            .ok_or_else(|| format!("blocks[{}].basis 缺失", bi))?;
        if basis_j.is_empty() || basis_j.len() > crate::sos::MAX_GRAM_BASIS {
            return Err(format!("blocks[{}].basis 长度须在 1..={} 内", bi, crate::sos::MAX_GRAM_BASIS));
        }
        let mut basis = Vec::with_capacity(basis_j.len());
        let mut seen = BTreeSet::new();
        for (i, item) in basis_j.iter().enumerate() {
            let exps = parse_exps(item, prob.vt.len(), &format!("blocks[{}].basis[{}]", bi, i))?;
            let mut m = Mono::one(nvars);
            for (pos, e) in exps.into_iter().enumerate() {
                let v = match &var_perm { Some(p) => p[pos], None => pos };
                if v < m.vars.len() { m.vars[v] = e; }
            }
            m = m.grow(nvars);
            // 检查自由变量合法性（复用目标的多项式普通性约束）
            for (vi, &e) in m.vars.iter().enumerate() {
                if e != 0 && !matches!(prob.vt.kinds.get(vi), Some(VarKind::Free(_))) {
                    return Err(format!("blocks[{}].basis 含非自由变量维度 {}", bi, vi));
                }
            }
            if !seen.insert(m.grow(prob.vt.len())) {
                return Err(format!("blocks[{}].basis 存在重复单项式", bi));
            }
            basis.push(m);
        }

        let gram_j = bj.get("gram").and_then(Json::as_array)
            .ok_or_else(|| format!("blocks[{}].gram 缺失", bi))?;
        let n = basis.len();
        if gram_j.len() != n {
            return Err(format!("blocks[{}].gram 行数与 basis 长度不一致", bi));
        }
        let mut gram = Vec::with_capacity(n);
        for i in 0..n {
            let row_j = gram_j[i].as_array().ok_or_else(|| format!("blocks[{}].gram[{}] 非数组", bi, i))?;
            if row_j.len() != n {
                return Err(format!("blocks[{}].gram[{}] 非方阵行", bi, i));
            }
            let mut row = Vec::with_capacity(n);
            for j in 0..n {
                row.push(parse_rational_cell(&row_j[j], &format!("blocks[{}].gram[{}][{}]", bi, i, j))?);
            }
            gram.push(row);
        }
        // 先精确验证 Gram PSD（复用 sos.rs 单一 Schur 补实现）
        verify_psd(&gram).map_err(|e| format!("blocks[{}] Gram 非半正定：{}", bi, e))?;
        // 精确重建 v^T G v
        let mut q_poly = Poly::zero();
        for i in 0..n {
            for j in 0..n {
                let c = &gram[i][j];
                if c.is_zero() { continue; }
                let mut mvars = vec![0u32; nvars];
                for v in 0..nvars {
                    mvars[v] = basis[i].vars.get(v).copied().unwrap_or(0)
                        + basis[j].vars.get(v).copied().unwrap_or(0);
                }
                let mut t = BTreeMap::new();
                t.insert(Mono { vars: mvars, exp: crate::poly::Angle::zero() }, c.clone());
                q_poly = q_poly.add(&Poly { terms: t })?;
            }
        }
        check_ordinary(&q_poly, &prob.vt, "Gram 重建多项式")?;
        let term = mult_poly.mul(&q_poly)?;
        total = total.add(&term)?;
        blocks.push(PsatzBlock { mult, basis, gram });
    }

    let mut eq_mults = Vec::with_capacity(eq_j.len());
    for (ei, ej) in eq_j.iter().enumerate() {
        let cidx = match ej.get("constraint") {
            Some(Json::Num(s)) => s.parse::<usize>().map_err(|_| "eq_mults.constraint 非法".to_string())?,
            _ => return Err("eq_mults 缺少整数 constraint 下标".into()),
        };
        let e_poly = prob.eqs.get(&cidx).ok_or_else(|| {
            format!("eq_mults[{}].constraint 引用了下标 {}，但它不是 = 型等式约束（或越界）", ei, cidx)
        })?;
        let terms_j = ej.get("terms").and_then(Json::as_array)
            .ok_or_else(|| format!("eq_mults[{}].terms 缺失", ei))?;
        if terms_j.is_empty() {
            return Err(format!("eq_mults[{}].terms 不能为空", ei));
        }
        let mut tmap: BTreeMap<Mono, Rational> = BTreeMap::new();
        for (ti, tj) in terms_j.iter().enumerate() {
            let exp_j = tj.get("exp").ok_or_else(|| format!("eq_mults[{}].terms[{}] 缺 exp", ei, ti))?;
            let exps = parse_exps(exp_j, prob.vt.len(), &format!("eq_mults[{}].terms[{}].exp", ei, ti))?;
            let coeff_j = tj.get("coeff").ok_or_else(|| format!("eq_mults[{}].terms[{}] 缺 coeff", ei, ti))?;
            let coeff = parse_rational_cell(coeff_j, &format!("eq_mults[{}].terms[{}].coeff", ei, ti))?;
            let mut m = Mono::one(nvars);
            for (pos, e) in exps.into_iter().enumerate() {
                let v = match &var_perm { Some(p) => p[pos], None => pos };
                if v < m.vars.len() { m.vars[v] = e; }
            }
            let entry = tmap.entry(m).or_insert_with(Rational::zero);
            *entry = &*entry + &coeff;
        }
        tmap.retain(|_, c| !c.is_zero());
        let h_poly = Poly { terms: tmap };
        check_ordinary(&h_poly, &prob.vt, "等式乘子 H")?;
        total = total.add(&h_poly.mul(e_poly)?)?;
        eq_mults.push(EqMult { constraint: cidx, poly: h_poly });
    }

    let residual = total.sub(&prob.target)?;
    if !residual.is_zero() {
        let preview: Vec<String> = residual.terms.iter().take(3)
            .map(|(m, c)| format!("{:?}: {}", m.vars, c))
            .collect();
        return Err(format!(
            "Positivstellensatz 恒等式不成立：残差非零（共 {} 项，示例 [{}]）",
            residual.terms.len(), preview.join("; ")
        ));
    }

    let description = format!(
        "精确 Positivstellensatz 证书：P = Σ mult_b·(v_bᵀG_b v_b) + Σ H_k·E_k；{} 个 SOS 乘子块（全部精确有理 Schur 补 PSD 验证通过）+ {} 个等式约束乘子；多项式恒等式逐项精确相符（零浮点）",
        blocks.len(), eq_mults.len()
    );
    Ok(PsatzCertificate { blocks, eq_mults, description })
}

/// 便捷入口：解析命题字符串并对给定证书 JSON 做精确验证。
pub fn check_for_claim(claim: &Claim, cert_json: &str) -> Result<(PolyProblem, PsatzCertificate), String> {
    let prob = prepare_problem(claim)?;
    let cert = verify_psatz_json(&prob, cert_json)?;
    Ok((prob, cert))
}

// ---------------------------------------------------------------- Lean 导出

fn is_valid_lean_ident(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'') {
        return false;
    }
    !matches!(s, "theorem" | "lemma" | "def" | "where" | "let" | "have" | "by" | "end"
        | "Type" | "Sort" | "Prop" | "fun" | "forall" | "if" | "then" | "else")
}

fn rat_to_lean(q: &Rational) -> String {
    let n = q.num.to_string();
    let d = q.den.to_string();
    if d == "1" {
        format!("({}:ℝ)", n)
    } else {
        format!("(({}:ℝ) / ({}:ℝ))", n, d)
    }
}

fn mono_lean(m: &Mono, vt: &VarTable) -> String {
    let mut parts = Vec::new();
    for (i, &e) in m.vars.iter().enumerate() {
        if e == 0 { continue; }
        let name = vt.name(i);
        if e == 1 { parts.push(name); } else { parts.push(format!("({} ^ {})", name, e)); }
    }
    if parts.is_empty() { "1".to_string() } else { parts.join(" * ") }
}

fn poly_lean(p: &Poly, vt: &VarTable) -> String {
    if p.terms.is_empty() {
        return "(0:ℝ)".to_string();
    }
    let mut parts = Vec::new();
    for (m, c) in &p.terms {
        if c.is_zero() { continue; }
        if m.is_one() {
            parts.push(rat_to_lean(c));
        } else if c.is_one() {
            parts.push(format!("({})", mono_lean(m, vt)));
        } else {
            parts.push(format!("({} * {})", rat_to_lean(c), mono_lean(m, vt)));
        }
    }
    if parts.is_empty() {
        "(0:ℝ)".to_string()
    } else {
        format!("({})", parts.join(" + "))
    }
}

/// 将已验证的精确有理半正定 Gram 矩阵分解为 `Σ d_k q_k²`（`d_k > 0` 有理数，`q_k` 为有理系数多项式）。
/// 使用精确有理对称高斯消元（LDLᵀ）：第 k 步在剩余对角元中寻找非零主元并同步交换行列、基单项式
/// 顺序及已完成列 L 的对应分量；PSD 矩阵若剩余对角元全为零，则剩余 Schur 补必为零矩阵，直接结束。
/// 内部再次精确展开 `Σ d_k q_k²` 与原 `basisᵀ G basis` 逐项比对，不一致则报错。
pub fn gram_to_squares(
    basis: &[Mono],
    gram: &[Vec<Rational>],
    nvars: usize,
) -> Result<Vec<(Rational, Poly)>, String> {
    let n = basis.len();
    if n == 0 || n > crate::sos::MAX_GRAM_BASIS || gram.len() != n || gram.iter().any(|r| r.len() != n) {
        return Err("gram_to_squares: 矩阵维数非法或不匹配".into());
    }
    verify_psd(gram)?;
    let mut mat = gram.to_vec();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut weights: Vec<Rational> = Vec::new();
    let mut cols: Vec<Vec<Rational>> = Vec::new();
    for k in 0..n {
        let i0 = match (k..n).find(|&i| !mat[i][i].is_zero()) {
            None => break,
            Some(v) => v,
        };
        if i0 != k {
            mat.swap(k, i0);
            for row in mat.iter_mut() { row.swap(k, i0); }
            perm.swap(k, i0);
            for c in cols.iter_mut() { c.swap(k, i0); }
        }
        let pivot = mat[k][k].clone();
        if !pivot.is_pos() {
            return Err(format!("内部错误：PSD 矩阵消元主元非正 {}", pivot));
        }
        let mut col_vec = vec![Rational::zero(); n];
        col_vec[k] = Rational::one();
        for i in (k + 1)..n {
            let factor = &mat[i][k] / &pivot;
            col_vec[i] = factor;
            for j in i..n {
                let sub = &(&mat[i][k] * &mat[k][j]) / &pivot;
                let val = &mat[i][j] - &sub;
                mat[i][j] = val.clone();
                mat[j][i] = val;
            }
        }
        weights.push(pivot);
        cols.push(col_vec);
    }

    let mut squares: Vec<(Rational, Poly)> = Vec::new();
    let mut rebuilt = Poly::zero();
    for (k, w) in weights.iter().enumerate() {
        let mut q = Poly::zero();
        for r in 0..n {
            let c = &cols[k][r];
            if c.is_zero() { continue; }
            let mut t = BTreeMap::new();
            t.insert(basis[perm[r]].grow(nvars), c.clone());
            q = q.add(&Poly { terms: t })?;
        }
        rebuilt = rebuilt.add(&q.mul(&q)?.scale(w))?;
        squares.push((w.clone(), q));
    }

    // 自检：精确展开 Σ d_k q_k² 与原 vᵀ G v 完全一致
    let mut orig_g = Poly::zero();
    for i in 0..n {
        for j in 0..n {
            let c = &gram[i][j];
            if c.is_zero() { continue; }
            let mut mv = vec![0u32; nvars];
            for v in 0..nvars {
                mv[v] = basis[i].vars.get(v).copied().unwrap_or(0)
                    + basis[j].vars.get(v).copied().unwrap_or(0);
            }
            let mut t = BTreeMap::new();
            t.insert(Mono { vars: mv, exp: crate::poly::Angle::zero() }, c.clone());
            orig_g = orig_g.add(&Poly { terms: t })?;
        }
    }
    if !rebuilt.sub(&orig_g)?.is_zero() {
        return Err("内部自检失败：LDLᵀ 平方和展开与原 Gram 多项式不一致".into());
    }
    Ok(squares)
}

/// 右嵌套加法树组装 `(expr_string, nonneg_proof_term_string)`，确保 `proof` 的类型严格为 `0 ≤ expr`。
fn combine_sum(parts: &[(String, String)]) -> Option<(String, String)> {
    if parts.is_empty() { return None; }
    if parts.len() == 1 { return Some(parts[0].clone()); }
    let (e0, p0) = &parts[0];
    let (rest_e, rest_p) = combine_sum(&parts[1..]).unwrap();
    Some((
        format!("({} + {})", e0, rest_e),
        format!("(add_nonneg {} {})", p0, rest_p),
    ))
}

/// 生成可直接用 Lean 4 + Mathlib 内核检查的定理文件源码。
pub fn to_lean_source(claim: &Claim, prob: &PolyProblem, cert: &PsatzCertificate) -> Result<String, String> {
    let nvars = prob.vt.len().max(1);
    // 收集出现的自由变量名
    let mut used: BTreeSet<usize> = BTreeSet::new();
    let mut collect_poly = |p: &Poly| {
        for m in p.terms.keys() {
            for (i, &e) in m.vars.iter().enumerate() {
                if e != 0 { used.insert(i); }
            }
        }
    };
    collect_poly(&prob.target);
    for p in prob.nonneg.values() { collect_poly(p); }
    for p in prob.eqs.values() { collect_poly(p); }

    let mut var_names: Vec<String> = Vec::new();
    let mut seen_names = BTreeSet::new();
    for idx in used {
        let name = prob.vt.name(idx);
        if !is_valid_lean_ident(&name) {
            return Err(format!("变量名 {} 不是合法 Lean 标识符，无法安全导出源码", name));
        }
        if seen_names.insert(name.clone()) {
            var_names.push(name);
        }
    }

    let mut binders = String::new();
    if !var_names.is_empty() {
        binders.push_str(&format!("({} : ℝ) ", var_names.join(" ")));
    }
    // 约束前提：非负写成 `0 ≤ (g_lean)`，等式写成 `(E_lean) = 0`，下标按原 where 顺序生成名称 h{c_idx}
    for (idx, c) in claim.constraints.iter().enumerate() {
        if let Some(g) = prob.nonneg.get(&idx) {
            binders.push_str(&format!("(h{} : 0 ≤ {}) ", idx, poly_lean(g, &prob.vt)));
        } else if let Some(e) = prob.eqs.get(&idx) {
            binders.push_str(&format!("(h{} : {} = 0) ", idx, poly_lean(e, &prob.vt)));
        } else {
            let _ = c;
        }
    }

    // 构造每个块及其内部平方项的非负证明项，并组装 S_part
    let mut block_parts: Vec<(String, String)> = Vec::new();
    let mut block_poly_exprs: Vec<String> = Vec::new();
    for (_bi, b) in cert.blocks.iter().enumerate() {
        let squares = gram_to_squares(&b.basis, &b.gram, nvars)?;
        let mut sq_parts: Vec<(String, String)> = Vec::new();
        for (d, q) in &squares {
            if d.is_zero() { continue; }
            let q_l = poly_lean(q, &prob.vt);
            let sq_expr = format!("({} ^ 2)", q_l);
            let sq_proof = format!("(sq_nonneg {})", q_l);
            if d.is_one() {
                sq_parts.push((sq_expr, sq_proof));
            } else {
                sq_parts.push((
                    format!("({} * {})", rat_to_lean(d), sq_expr),
                    format!("(mul_nonneg (by norm_num) {})", sq_proof),
                ));
            }
        }
        if sq_parts.is_empty() { continue; }
        let (sq_e, sq_p) = combine_sum(&sq_parts).unwrap();
        // 块乘子：由非负约束相乘得到
        // 计算该块对应的精确多项式 mult_b * (v^T G v)，并单独生成一个 `ring` 小引理，避免单行巨型表达式
        let mut b_poly = Poly::zero();
        let n = b.basis.len();
        for ii in 0..n {
            for jj in 0..n {
                let c = &b.gram[ii][jj];
                if c.is_zero() { continue; }
                let mut mvars = vec![0u32; nvars];
                for v in 0..nvars {
                    mvars[v] = b.basis[ii].vars.get(v).copied().unwrap_or(0)
                        + b.basis[jj].vars.get(v).copied().unwrap_or(0);
                }
                let mut t = BTreeMap::new();
                t.insert(Mono { vars: mvars, exp: crate::poly::Angle::zero() }, c.clone());
                b_poly = b_poly.add(&Poly { terms: t })?;
            }
        }
        let mut mpoly = Poly::one(nvars);
        for &cidx in &b.mult {
            mpoly = mpoly.mul(prob.nonneg.get(&cidx).unwrap())?;
        }
        b_poly = mpoly.mul(&b_poly)?;
        block_poly_exprs.push(poly_lean(&b_poly, &prob.vt));

        if b.mult.is_empty() {
            block_parts.push((sq_e, sq_p));
        } else {
            let mut m_exprs = Vec::new();
            let mut m_proofs = Vec::new();
            for &cidx in &b.mult {
                let g = prob.nonneg.get(&cidx).unwrap();
                m_exprs.push(poly_lean(g, &prob.vt));
                m_proofs.push(format!("h{}", cidx));
            }
            // 从右往左构造乘积表达式与 mul_nonneg 证明项，使二者形状严格一致
            let mut me = m_exprs.last().unwrap().clone();
            let mut mp = m_proofs.last().unwrap().clone();
            for k in (0..m_exprs.len() - 1).rev() {
                me = format!("({} * {})", m_exprs[k], me);
                mp = format!("(mul_nonneg {} {})", m_proofs[k], mp);
            }
            block_parts.push((
                format!("({} * {})", me, sq_e),
                format!("(mul_nonneg {} {})", mp, sq_p),
            ));
        }
    }
    let (s_part_e, s_part_p) = combine_sum(&block_parts)
        .ok_or("证书所有 Gram 块展开后均为零，无法构造目标非负证明")?;

    // 等式乘子尾巴与重写脚本
    let mut eq_exprs: Vec<String> = Vec::new();
    let mut eq_rw_names: Vec<String> = Vec::new();
    for em in &cert.eq_mults {
        let h_l = poly_lean(&em.poly, &prob.vt);
        let e_l = poly_lean(prob.eqs.get(&em.constraint).unwrap(), &prob.vt);
        eq_exprs.push(format!("({} * ({}))", h_l, e_l));
        let rw_name = format!("h{}", em.constraint);
        if !eq_rw_names.contains(&rw_name) {
            eq_rw_names.push(rw_name);
        }
    }

    let import_src = crate::lean::mathlib_import_source(Some(claim));
    let p_lean = poly_lean(&prob.target, &prob.vt);

    // 分块桥接引理：每块 sq_expr 对应一个局部变量名 blk{i}（由 ring 证明其定义等式，内核缓存不重复展开）
    let mut body = String::new();
    // 直接以 `have hsum : P = sum block_poly_exprs + tail` 形式证明，左边是精简的多项式展开，右边每块是低次小多项式
    let sum_bpoly = if block_poly_exprs.is_empty() { "0".to_string() } else { block_poly_exprs.iter().map(|x| format!("({})", x)).collect::<Vec<_>>().join(" + ") };
    if eq_exprs.is_empty() {
        body.push_str(&format!(
            "  have heq : {} = ({}) := by ring\n  rw [heq]\n  have hs : ({}) = ({}) := by ring\n  rw [hs]\n  exact {}\n",
            p_lean, sum_bpoly, sum_bpoly, s_part_e, s_part_p
        ));
    } else {
        let tail_e = eq_exprs.join(" + ");
        let tail_e_paren = format!("({})", tail_e);
        body.push_str(&format!(
            "  have heq : {} = (({}) + {}) := by ring\n  rw [heq]\n  have hs : ({}) = ({}) := by ring\n  rw [hs]\n  have htail : {} = 0 := by\n    rw [{}]\n    ring\n  rw [htail, add_zero]\n  exact {}\n",
            p_lean, sum_bpoly, tail_e_paren, sum_bpoly, s_part_e, tail_e_paren, eq_rw_names.join(", "), s_part_p
        ));
    }

    Ok(format!(
        "{}\nset_option maxRecDepth 200000\nset_option maxHeartbeats 4000000\nset_option linter.unreachableTactic false\nset_option linter.unusedTactic false\n\n/-- Positivstellensatz certificate verified by DMVK; independently checked here by Lean kernel. -/\ntheorem dmvk_psatz {}: (0 : ℝ) ≤ {} := by\n{}\n#print axioms dmvk_psatz\n",
        import_src, binders, p_lean, body
    ))
}

/// 导出 Lean 源码中的辅助信息：变量名列表、非负前提 (约束原下标, Lean 表达式)、等式前提 (约束原下标, Lean 表达式) 与目标多项式 Lean 串。
pub fn describe_lean_parts(prob: &PolyProblem) -> (Vec<String>, Vec<(usize, String)>, Vec<(usize, String)>, String) {
    let nvars = prob.vt.len().max(1);
    let mut names = Vec::new();
    for (i, vk) in prob.vt.kinds.iter().enumerate() {
        if matches!(vk, crate::poly::VarKind::Free(_)) {
            let nm = prob.vt.name(i);
            let _ = nvars;
            names.push(nm);
        }
    }
    let mut nonneg = Vec::new();
    for (&idx, g) in &prob.nonneg {
        nonneg.push((idx, format!("0 ≤ {}", poly_lean(g, &prob.vt))));
    }
    let mut eqs = Vec::new();
    for (&idx, e) in &prob.eqs {
        eqs.push((idx, format!("{} = 0", poly_lean(e, &prob.vt))));
    }
    let target = poly_lean(&prob.target, &prob.vt);
    (names, nonneg, eqs, target)
}

/// 用 Lean 4 内核独立验证证书导出的定理，并核查公理中无 `sorryAx`。
pub fn prove_with_lean(
    claim: &Claim,
    prob: &PolyProblem,
    cert: &PsatzCertificate,
) -> Result<(String, String), String> {
    let bin = crate::lean::lean_binary()
        .ok_or("未找到 lean 可执行文件（请设置环境变量 DMVK_LEAN）")?;
    if !crate::lean::mathlib_available() {
        return Err("Mathlib 窄导入探测未通过，无法执行 Lean 内核独立证明（不伪造 PROVEN）".into());
    }
    let ml = crate::lean::mathlib_path();
    let source = to_lean_source(claim, prob, cert)?;
    let (ok, out) = crate::lean::run_lean(&bin, &source, ml.as_deref())?;
    if !ok {
        return Err(format!("Lean 内核拒绝导出的证明：\n{}", out));
    }
    if out.contains("sorryAx") || !out.contains("dmvk_psatz") {
        return Err(format!("Lean 公理审计异常（可能含 sorryAx）：\n{}", out));
    }
    Ok((source, out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;

    fn claim_of(s: &str) -> Claim {
        parser::parse(s).unwrap().claim
    }

    #[test]
    fn psatz_product_multiplier_and_strict_rejections() {
        let claim = claim_of("x*y >= 0 where x >= 0, y >= 0");
        let ok_json = r#"{"schema":"psatz-v1","blocks":[{"mult":[0,1],"basis":[[0,0]],"gram":[["1"]]}],"eq_mults":[]}"#;
        let (prob, cert) = check_for_claim(&claim, ok_json).unwrap();
        assert_eq!(cert.blocks.len(), 1);
        // float coefficient must be rejected
        let bad_float = r#"{"schema":"psatz-v1","blocks":[{"mult":[],"basis":[[0,0]],"gram":[["0.5"]]}],"eq_mults":[]}"#;
        assert!(verify_psatz_json(&prob, bad_float).is_err());
        // mult index out of range
        let bad_mult = r#"{"schema":"psatz-v1","blocks":[{"mult":[5],"basis":[[0,0]],"gram":[["1"]]}],"eq_mults":[]}"#;
        assert!(verify_psatz_json(&prob, bad_mult).is_err());
        // wrong identity must be rejected
        let bad_id = r#"{"schema":"psatz-v1","blocks":[{"mult":[],"basis":[[1,0]],"gram":[["1"]]}],"eq_mults":[]}"#;
        assert!(verify_psatz_json(&prob, bad_id).is_err());
    }

    #[test]
    fn psatz_eq_multiplier_identity_and_ldlt() {
        let claim = claim_of("x - 1 >= 0 where x = 2");
        let json_s = r#"{"schema":"psatz-v1","blocks":[{"mult":[],"basis":[[0]],"gram":[["1"]]}],"eq_mults":[{"constraint":0,"terms":[{"exp":[0],"coeff":"1"}]}]}"#;
        let (prob, cert) = check_for_claim(&claim, json_s).unwrap();
        assert_eq!(cert.eq_mults.len(), 1);

        // non-diagonal Gram with pivot permutation
        let basis = vec![
            Mono { vars: vec![0, 0], exp: crate::poly::Angle::zero() },
            Mono { vars: vec![1, 0], exp: crate::poly::Angle::zero() },
            Mono { vars: vec![0, 1], exp: crate::poly::Angle::zero() },
        ];
        let two = Rational::from_i64(2);
        let four = Rational::from_i64(4);
        let gram = vec![
            vec![Rational::zero(), Rational::zero(), Rational::zero()],
            vec![Rational::zero(), four.clone(), two.clone()],
            vec![Rational::zero(), two.clone(), four.clone()],
        ];
        // swap columns to test nonzero off-diagonal pivot selection
        let perm_gram = vec![
            vec![gram[1][1].clone(), gram[1][0].clone(), gram[1][2].clone()],
            vec![gram[0][1].clone(), gram[0][0].clone(), gram[0][2].clone()],
            vec![gram[2][1].clone(), gram[2][0].clone(), gram[2][2].clone()],
        ];
        let sqs = gram_to_squares(&basis, &perm_gram, 2).unwrap();
        assert!(!sqs.is_empty());
        for (d, _) in &sqs { assert!(d.is_pos()); }

        if std::env::var_os("DMVK_LEAN").is_some() && std::env::var_os("DMVK_MATHLIB").is_some() {
            let (_, out) = prove_with_lean(&claim, &prob, &cert).expect("Lean kernel should verify eq-multiplier certificate");
            assert!(!out.contains("sorryAx"));

            let prod_claim = claim_of("x*y >= 0 where x >= 0, y >= 0");
            let (p2, c2) = check_for_claim(&prod_claim,
                r#"{"schema":"psatz-v1","blocks":[{"mult":[0,1],"basis":[[0,0]],"gram":[["1"]]}],"eq_mults":[]}"#).unwrap();
            let (_, out2) = prove_with_lean(&prod_claim, &p2, &c2).expect("Lean kernel should verify product-multiplier certificate");
            assert!(!out2.contains("sorryAx"));
        }
    }

    #[test]
    fn psatz_explicit_vars_reorders_coordinates() {
        // 内部槽位顺序为 [y, x]（y 先出场），证书 vars 显式声明 ["x","y"] 时 exp=[0,1] 必须解析为 y。
        let c2 = claim_of("y^2 - x*y >= 0 where y - x = 0");
        let j = r#"{"schema":"psatz-v1","vars":["x","y"],"blocks":[],"eq_mults":[{"constraint":0,"terms":[{"exp":[0,1],"coeff":"1"}]}]}"#;
        let (prob, cert) = check_for_claim(&c2, j).expect("explicit vars must reorder exp correctly");
        assert_eq!(cert.eq_mults.len(), 1);
        assert!(!prob.target.is_zero());
        let j_bad = r#"{"schema":"psatz-v1","vars":["y","x"],"blocks":[],"eq_mults":[{"constraint":0,"terms":[{"exp":[0,1],"coeff":"1"}]}]}"#;
        assert!(verify_psatz_json(&prob, j_bad).is_err());
        let j_dup = r#"{"schema":"psatz-v1","vars":["x","x"],"blocks":[],"eq_mults":[{"constraint":0,"terms":[{"exp":[0,1],"coeff":"1"}]}]}"#;
        assert!(verify_psatz_json(&prob, j_dup).is_err());
    }

    #[test]
    fn psatz_equality_constraint_cannot_be_nonneg_mult() {
        let eq_claim = claim_of("x*y >= 0 where x = 1, y >= 0");
        // force a nonneg multiplication that uses [0] (the equality constraint index)
        let bad = r#"{"schema":"psatz-v1","blocks":[{"mult":[0],"basis":[[0,0]],"gram":[["1"]]}],"eq_mults":[]}"#;
        let prob = prepare_problem(&eq_claim).unwrap();
        assert!(verify_psatz_json(&prob, bad).is_err());
    }
}
