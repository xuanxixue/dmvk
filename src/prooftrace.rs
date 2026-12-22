//! Proof Trace Engine —— 数学内核真实推导轨迹引擎
//!
//! 设计原则（不可违背）：
//!   1. 轨迹由内核在执行数学操作时**同步产生**，不是 AI 事后编造的解释。
//!   2. 可视化层只读轨迹，绝不反向生成或修改数学结论。
//!   3. 每步记录操作、规则、条件和证书说明；这些说明不是 Lean 证明对象。
//!   4. 哈希链绑定每一步，可检查保存内容是否仍与原链一致；它不认证来源，
//!      因为修改者仍可重算一条新链。
//!   5. 独立结构检查器复核链头、步骤哈希、编号、父步骤和相邻步骤衔接；
//!      它不重新执行数学规则，也不重算最终结论。
//!
//! 区分两类轨迹：
//!   - Computation（计算轨迹）：真实发生的数学计算（展开、合并、消元...）
//!   - Proof（证明轨迹）：每个逻辑推理步骤及其证明依据
//! 二者可关联，但不混为一谈。

use crate::sha256;
use crate::cert::jstr;

/// 轨迹类别：计算轨迹 vs 证明轨迹（不可混同）
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TraceKind {
    Computation,
    Proof,
}

impl TraceKind {
    pub fn name(&self) -> &'static str {
        match self {
            TraceKind::Computation => "computation",
            TraceKind::Proof => "proof",
        }
    }
}

/// 一个推导步骤：内核真实执行的一次数学操作。
#[derive(Clone, Debug)]
pub struct TraceStep {
    /// 步骤编号（从 0 开始）
    pub step_id: usize,
    /// 轨迹类别
    pub kind: TraceKind,
    /// 实际执行的数学操作（如 "distribute", "combine_like_terms", "row_reduce", "diff_pow"）
    pub operation: String,
    /// 操作前的表达式（结构化，通常是 Math IR 的规范化字符串）
    pub input_ast: String,
    /// 操作后的表达式
    pub output_ast: String,
    /// 使用的数学规则标识（如 "distrib_mul_add", "pow_rule", "gauss_elim"）
    pub rule_id: String,
    /// 适用条件（如定义域约束、n≥0）；空表示无条件
    pub conditions: Vec<String>,
    /// 该变换合法性的证书内容（可独立检查）
    pub certificate: String,
    /// 依赖的前置步骤编号
    pub parent_steps: Vec<usize>,
    /// 前一步哈希（哈希链）
    pub prev_hash: String,
    /// 本步哈希 = sha256(step_id|kind|operation|input|output|rule|conditions|cert|parents|prev_hash)
    pub hash: String,
}

impl TraceStep {
    /// 由内核构造一步——hash 在此计算，调用方无法伪造。
    pub fn new(
        step_id: usize,
        kind: TraceKind,
        operation: &str,
        input_ast: &str,
        output_ast: &str,
        rule_id: &str,
        conditions: Vec<String>,
        certificate: &str,
        parent_steps: Vec<usize>,
        prev_hash: &str,
    ) -> TraceStep {
        let mut step = TraceStep {
            step_id,
            kind,
            operation: operation.to_string(),
            input_ast: input_ast.to_string(),
            output_ast: output_ast.to_string(),
            rule_id: rule_id.to_string(),
            conditions,
            certificate: certificate.to_string(),
            parent_steps,
            prev_hash: prev_hash.to_string(),
            hash: String::new(),
        };
        step.hash = step.compute_hash();
        step
    }

    /// 重算本步哈希（用于验证，不依赖已存的值）
    pub fn compute_hash(&self) -> String {
        let payload = format!(
            "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            self.step_id,
            self.kind.name(),
            self.operation,
            self.input_ast,
            self.output_ast,
            self.rule_id,
            self.conditions.join(","),
            self.certificate,
            self.parent_steps.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(","),
            self.prev_hash
        );
        sha256::hexdigest(payload.as_bytes())
    }

    /// 校验本步哈希未被篡改
    pub fn hash_ok(&self) -> bool {
        self.hash == self.compute_hash()
    }

    pub fn to_json(&self) -> String {
        format!(
            concat!(
                "{{\"step_id\":{},\"kind\":{},\"operation\":{},\"input_ast\":{},\"output_ast\":{},",
                "\"rule_id\":{},\"conditions\":{},\"certificate\":{},\"parent_steps\":{},",
                "\"prev_hash\":{},\"hash\":{}}}"
            ),
            self.step_id,
            jstr(self.kind.name()),
            jstr(&self.operation),
            jstr(&self.input_ast),
            jstr(&self.output_ast),
            jstr(&self.rule_id),
            crate::cert::jarr(&self.conditions),
            jstr(&self.certificate),
            format!("[{}]", self.parent_steps.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(",")),
            jstr(&self.prev_hash),
            jstr(&self.hash)
        )
    }
}

/// 完整推导轨迹
#[derive(Clone, Debug)]
pub struct Trace {
    /// 轨迹所属命题（输入字符串）
    pub claim: String,
    /// 步骤序列
    pub steps: Vec<TraceStep>,
    /// 最终结论（内核 Verdict 名）
    pub verdict: String,
    /// 链头（genesis hash）
    pub genesis: String,
}

impl Trace {
    pub fn new(claim: &str) -> Trace {
        let genesis = sha256::hexdigest(format!("dmvk-trace-genesis|{}", claim).as_bytes());
        Trace {
            claim: claim.to_string(),
            steps: Vec::new(),
            verdict: String::new(),
            genesis,
        }
    }

    /// 内核追加一步——自动接上哈希链，调用方无法指定 hash/prev_hash。
    pub fn push(
        &mut self,
        kind: TraceKind,
        operation: &str,
        input_ast: &str,
        output_ast: &str,
        rule_id: &str,
        conditions: Vec<String>,
        certificate: &str,
        parent_steps: Vec<usize>,
    ) -> usize {
        let id = self.steps.len();
        let prev = if id == 0 {
            self.genesis.clone()
        } else {
            self.steps[id - 1].hash.clone()
        };
        let step = TraceStep::new(
            id, kind, operation, input_ast, output_ast, rule_id,
            conditions, certificate, parent_steps, &prev,
        );
        self.steps.push(step);
        id
    }

    /// 独立轨迹结构与哈希链检查。
    /// 返回 (结构和链是否一致, 检查报告)。这不会认证来源，也不会独立证明
    /// 每条数学变换合法或重算最终 verdict。
    ///
    /// 检查项：
    ///   1. 每步哈希正确（防篡改）
    ///   2. 哈希链连续（prev_hash 接得上）
    ///   3. 步骤编号连续、parent_steps 引用合法（只指向前面的步骤）
    ///   4. 相邻步骤的 input/output 衔接（下一步输入 = 本步输出，除非有分支）
    ///   5. 每步 certificate 字段非空（只检查存在，不验证内容）
    pub fn replay_verify(&self) -> (bool, Vec<String>) {
        let mut report = Vec::new();
        let mut all_ok = true;
        let expected_genesis = sha256::hexdigest(
            format!("dmvk-trace-genesis|{}", self.claim).as_bytes(),
        );
        if self.genesis != expected_genesis {
            all_ok = false;
            report.push("✗ 链头与命题不匹配".to_string());
        }

        if self.steps.is_empty() {
            if all_ok {
                report.push("✓ 空轨迹的命题链头一致（没有数学步骤可验证）".to_string());
            } else {
                report.push("✗ 空轨迹链头检查失败".to_string());
            }
            return (all_ok, report);
        }

        let mut expected_prev = self.genesis.clone();
        for (i, step) in self.steps.iter().enumerate() {
            // 1. 哈希校验
            if step.step_id != i {
                all_ok = false;
                report.push(format!("✗ 步骤 {} 编号不连续（期望 {}）", step.step_id, i));
            }
            if !step.hash_ok() {
                all_ok = false;
                report.push(format!("✗ 步骤 {} 哈希不匹配（内容被篡改）", i));
            }
            // 2. 链连续性
            if step.prev_hash != expected_prev {
                all_ok = false;
                report.push(format!("✗ 步骤 {} 前哈希断链", i));
            }
            // 3. parent 引用合法（只能指向之前的步骤）
            for &p in &step.parent_steps {
                if p >= i {
                    all_ok = false;
                    report.push(format!("✗ 步骤 {} 父步骤 {} 非法（须 < {}）", i, p, i));
                }
            }
            // 4. 证书非空（无依据的变换不可信）
            if step.certificate.is_empty() {
                all_ok = false;
                report.push(format!("✗ 步骤 {} 证书为空（无变换依据）", i));
            }
            // 5. 衔接检查（线性链：下一步输入应等于本步输出）
            if i > 0 && step.parent_steps.len() == 1 && step.parent_steps[0] == i - 1 {
                let prev_out = &self.steps[i - 1].output_ast;
                if &step.input_ast != prev_out {
                    all_ok = false;
                    report.push(format!(
                        "✗ 步骤 {} 输入与前一步输出不衔接（{} ≠ {}）",
                        i, step.input_ast, prev_out
                    ));
                }
            }
            if step.hash_ok() && step.prev_hash == expected_prev {
                report.push(format!(
                    "✓ 步骤 {} [{}] {} : {} → {}（规则 {}）",
                    i, step.kind.name(), step.operation,
                    step.input_ast, step.output_ast, step.rule_id
                ));
            }
            expected_prev = step.hash.clone();
        }

        if all_ok {
            report.push(format!(
                "✓ 结构与哈希链一致：检查了 {} 步；未独立验证数学变换或来源",
                self.steps.len()
            ));
        } else {
            report.push("✗ 结构或哈希链检查失败".to_string());
        }
        (all_ok, report)
    }

    /// Re-execute the deterministic algebra rules represented by a trace.
    ///
    /// `replay_verify` intentionally remains an integrity/structure check for
    /// backwards compatibility.  This method adds a stronger result for traces
    /// emitted by `algebra_trace::trace_polynomial_identity`: it parses the
    /// original claim, lowers both sides through the kernel, recomputes the
    /// polynomial difference, and checks the recorded subtract/canonicalize/
    /// zero-test outputs.  Traces containing rules outside this small, explicit
    /// replay vocabulary are reported as unsupported rather than being marked
    /// mathematically verified.
    pub fn verified_replay(&self) -> (bool, Vec<String>) {
        let (integrity_ok, mut report) = self.replay_verify();
        if !integrity_ok {
            report.push("✗ 未执行数学重放：轨迹完整性检查已失败".to_string());
            return (false, report);
        }
        if self.steps.is_empty() {
            report.push("✗ 未执行数学重放：轨迹为空".to_string());
            return (false, report);
        }

        // Polynomial differentiation traces have a separate, deliberately
        // small replay vocabulary. Recompute the derivative from the source
        // expression and compare every recorded field before reporting success.
        if self.claim.starts_with("d/d") {
            return self.verified_polynomial_derivative_replay(report);
        }
        if self.steps.len() != 4 {
            report.push("✗ 数学重放仅支持完整的四步多项式恒等轨迹".to_string());
            return (false, report);
        }

        let parsed = match crate::parser::parse(&self.claim) {
            Ok(p) => p,
            Err(e) => {
                report.push(format!("✗ 数学重放失败：原始命题无法解析：{}", e));
                return (false, report);
            }
        };
        if !parsed.claim.constraints.is_empty() {
            report.push("✗ 多项式重放只验证无约束命题；不推断带约束命题的真假".to_string());
            return (false, report);
        }
        let lowered = match crate::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs) {
            Ok(v) => v,
            Err(e) => {
                report.push(format!("✗ 数学重放失败：命题无法下降到代数内核：{}", e));
                return (false, report);
            }
        };
        let n = lowered.vt.len();
        if lowered.lhs.den != crate::poly::Poly::one(n) || lowered.rhs.den != crate::poly::Poly::one(n) {
            report.push("✗ 数学重放仅支持多项式等式，不支持有理式交叉相乘轨迹".to_string());
            return (false, report);
        }
        let lhs = match lowered.lhs.num.mul(&lowered.rhs.den) {
            Ok(v) => v,
            Err(e) => {
                report.push(format!("✗ 数学重放失败：左式交叉相乘失败：{}", e));
                return (false, report);
            }
        };
        let rhs = match lowered.rhs.num.mul(&lowered.lhs.den) {
            Ok(v) => v,
            Err(e) => {
                report.push(format!("✗ 数学重放失败：右式交叉相乘失败：{}", e));
                return (false, report);
            }
        };
        let diff = match lhs.sub(&rhs) {
            Ok(v) => v.grow(n),
            Err(e) => {
                report.push(format!("✗ 数学重放失败：多项式减法失败：{}", e));
                return (false, report);
            }
        };
        let diff_str = diff.to_string_with(&lowered.vt, true);
        let lhs_text = crate::normalize::canon(&parsed.claim.lhs);
        let rhs_text = crate::normalize::canon(&parsed.claim.rhs);
        let expected_subtract = format!("{} - ({}) = {}", lhs_text, rhs_text, diff_str);
        let is_zero = diff.is_zero();
        let expected_verdict = if is_zero { "差为零 → 多项式环中恒等" } else { "差非零 → 非恒等" };
        let (final_operation, final_rule, final_output) = if parsed.claim.rel == crate::ast::Rel::Eq {
            (
                "check_zero",
                if is_zero { "zero_ideal_membership" } else { "nonzero_difference" },
                expected_verdict.to_string(),
            )
        } else {
            if !lowered.rules.is_empty() || !lowered.opaque_notes.is_empty() {
                report.push("✗ 常数关系重放不接受语义重写或不透明函数".to_string());
                return (false, report);
            }
            let q = match diff.as_constant() {
                Some(q) => q,
                None => {
                    report.push("✗ 不等式数学重放目前仅支持经精确化简后的常数差；非线性差值不推断真假".to_string());
                    return (false, report);
                }
            };
            let ord = q.cmp_exact(&crate::rational::Rational::zero());
            let holds = match parsed.claim.rel {
                crate::ast::Rel::Eq => ord == std::cmp::Ordering::Equal,
                crate::ast::Rel::Ne => ord != std::cmp::Ordering::Equal,
                crate::ast::Rel::Lt => ord == std::cmp::Ordering::Less,
                crate::ast::Rel::Le => ord != std::cmp::Ordering::Greater,
                crate::ast::Rel::Gt => ord == std::cmp::Ordering::Greater,
                crate::ast::Rel::Ge => ord != std::cmp::Ordering::Less,
            };
            (
                "check_relation",
                if holds { "constant_relation_true" } else { "constant_relation_false" },
                format!("常数差 {} {} 0 → {}", q, parsed.claim.rel.sym(), if holds { "成立" } else { "不成立" }),
            )
        };
        let expected = [
            ("parse", "parse_to_poly", self.claim.as_str(), lhs_text.as_str(), &[][..]),
            ("subtract_rhs", "poly_sub", lhs_text.as_str(), expected_subtract.as_str(), &[0][..]),
            ("canonicalize", "poly_canonical_form", expected_subtract.as_str(), diff_str.as_str(), &[1][..]),
            (final_operation, final_rule, diff_str.as_str(), final_output.as_str(), &[1, 2][..]),
        ];
        for (i, (step, (operation, rule, input, output, parents))) in self.steps.iter().zip(expected.iter()).enumerate() {
            let expected_kind = if i == 3 { TraceKind::Proof } else { TraceKind::Computation };
            if step.kind != expected_kind || step.operation != *operation || step.rule_id != *rule
                || step.input_ast != *input || step.output_ast != *output
                || step.parent_steps != *parents || !step.conditions.is_empty()
            {
                report.push(format!("✗ 数学重放步骤 {} 与内核重算记录不一致", i));
                return (false, report);
            }
            report.push(format!("✓ 数学重放步骤 {} [{}] 与内核重算一致", i, operation));
        }
        if parsed.claim.rel != crate::ast::Rel::Eq {
            report.push(format!("✓ 数学重放通过：重新计算常数差并精确比较关系 {}；轨迹检查不会改写 verdict 字段", parsed.claim.rel.sym()));
        } else if is_zero {
            report.push("✓ 数学重放通过：差值与零性由内核重新计算；该范围内确认多项式恒等式".to_string());
        } else {
            report.push("✓ 数学计算重放通过：差值确为非零多项式；这不构成受约束命题的反例，也不授权 REFUTED".to_string());
        }
        (true, report)
    }

    /// Independently recompute a polynomial derivative trace. The accepted
    /// grammar is d/d<variable> <polynomial> and both the source and result
    /// must remain in the exact polynomial fragment (no variable division,
    /// negative or symbolic powers, or opaque functions). Nonzero constant
    /// denominators are accepted. This is a deterministic replay
    /// of the kernel's symbolic differentiation, not a Lean proof object.
    fn verified_polynomial_derivative_replay(&self, mut report: Vec<String>) -> (bool, Vec<String>) {
        let Some(rest) = self.claim.strip_prefix("d/d") else {
            report.push("✗ 导数重放命题格式无效".to_string());
            return (false, report);
        };
        let Some((var, source)) = rest.split_once(' ') else {
            report.push("✗ 导数重放命题格式无效；应为 d/d变量 多项式".to_string());
            return (false, report);
        };
        if !crate::algebra_trace::valid_derivative_variable(var)
            || source.trim().is_empty() || source.trim() != source
        {
            report.push("✗ 导数重放命题包含空变量或非规范空白".to_string());
            return (false, report);
        }
        if self.steps.len() != 2 {
            report.push("✗ 多项式导数重放仅支持两步轨迹".to_string());
            return (false, report);
        }
        let parsed = match crate::parser::parse(&format!("{} = 0", source)) {
            Ok(p) => p,
            Err(e) => {
                report.push(format!("✗ 导数重放无法解析源表达式：{}", e));
                return (false, report);
            }
        };
        if !parsed.claim.constraints.is_empty() || parsed.claim.rel != crate::ast::Rel::Eq
            || parsed.claim.rhs != crate::ast::Expr::num(0)
            || !crate::algebra_trace::is_polynomial_expr(&parsed.claim.lhs)
        {
            report.push("✗ 导数重放只接受规范的多项式源表达式".to_string());
            return (false, report);
        }
        let derived = match crate::calculus::diff(&parsed.claim.lhs, var) {
            Ok(d) if d.conditions.is_empty() && crate::algebra_trace::is_polynomial_expr(&d.expr) => d.expr,
            Ok(_) => {
                report.push("✗ 导数结果离开无条件多项式片段，拒绝数学重放".to_string());
                return (false, report);
            }
            Err(e) => {
                report.push(format!("✗ 导数重放失败：{}", e));
                return (false, report);
            }
        };
        let output = derived.to_string();
        let expected = [
            ("parse", "parse_polynomial", self.claim.as_str(), source, &[][..]),
            ("differentiate", "polynomial_derivative", source, output.as_str(), &[0][..]),
        ];
        for (i, (step, (operation, rule, input, output, parents))) in
            self.steps.iter().zip(expected.iter()).enumerate()
        {
            let expected_kind = TraceKind::Computation;
            if step.kind != expected_kind
                || step.operation != *operation
                || step.rule_id != *rule
                || step.input_ast != *input
                || step.output_ast != *output
                || step.parent_steps != *parents
                || !step.conditions.is_empty()
                || step.certificate != if i == 0 { "parsed exact polynomial expression" } else { "recomputed by the deterministic polynomial differentiation rules" }
            {
                report.push(format!("✗ 多项式导数重放步骤 {} 与内核重算不一致", i));
                return (false, report);
            }
            report.push(format!("✓ 多项式导数重放步骤 {} [{}] 与内核重算一致", i, operation));
        }
        report.push("✓ 多项式导数计算已确定性重放；该轨迹是计算记录，不是 Lean 证明对象".to_string());
        (true, report)
    }

    pub fn to_json(&self) -> String {
        let steps: Vec<String> = self.steps.iter().map(|s| s.to_json()).collect();
        format!(
            "{{\"claim\":{},\"verdict\":{},\"genesis\":{},\"steps\":[{}]}}",
            jstr(&self.claim),
            jstr(&self.verdict),
            jstr(&self.genesis),
            steps.join(",")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn generated_trace(claim: &str) -> Trace {
        let parsed = crate::parser::parse(claim).unwrap();
        let lowered = crate::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs).unwrap();
        crate::algebra_trace::trace_polynomial_identity(
            claim,
            &crate::normalize::canon(&parsed.claim.lhs),
            &crate::normalize::canon(&parsed.claim.rhs),
            &lowered.lhs.num,
            &lowered.rhs.num,
            &lowered.vt,
        )
    }

    #[test]
    fn trace_hash_chain_and_replay() {
        let mut t = Trace::new("(x+1)(x-1) = x^2-1");
        t.push(
            TraceKind::Computation, "distribute", "(x+1)(x-1)",
            "x*x + x*(-1) + 1*x + 1*(-1)", "distrib_mul_add",
            vec![], "分配律展开：∀a b c, (a+b)c = ac+bc",
            vec![],
        );
        t.push(
            TraceKind::Computation, "combine", "x*x + x*(-1) + 1*x + 1*(-1)",
            "x^2 - x + x - 1", "mul_self_to_pow",
            vec![], "x*x = x^2（幂定义）；符号乘法",
            vec![0],
        );
        t.push(
            TraceKind::Computation, "combine", "x^2 - x + x - 1",
            "x^2 - 1", "add_inverse_cancel",
            vec![], "-x + x = 0（加法逆元）",
            vec![1],
        );
        assert_eq!(t.steps.len(), 3);
        let (ok, report) = t.replay_verify();
        assert!(ok, "轨迹应通过重放：{}", report.join("; "));
    }

    #[test]
    fn verified_replay_recomputes_algebra_trace() {
        let mut vt = crate::poly::VarTable::new();
        let x = vt.free("x");
        let one = crate::poly::Poly::constant(crate::rational::Rational::from_i64(1), 1);
        let xp = crate::poly::Poly::var(x, 1);
        let lhs = xp.add(&one).unwrap().mul(&xp.sub(&one).unwrap()).unwrap();
        let rhs = xp.pow(2).unwrap().sub(&one).unwrap();
        let claim = "(x+1)(x-1) = x^2-1";
        let parsed = crate::parser::parse(claim).unwrap();
        let lhs_display = crate::normalize::canon(&parsed.claim.lhs);
        let rhs_display = crate::normalize::canon(&parsed.claim.rhs);
        let t = crate::algebra_trace::trace_polynomial_identity(
            claim, &lhs_display, &rhs_display, &lhs, &rhs, &vt,
        );
        let (ok, report) = t.verified_replay();
        assert!(ok, "数学重放应通过：{}", report.join("; "));
    }

    #[test]
    fn verified_replay_rejects_rehashed_semantic_tampering() {
        let mut vt = crate::poly::VarTable::new();
        let x = vt.free("x");
        let one = crate::poly::Poly::constant(crate::rational::Rational::from_i64(1), 1);
        let xp = crate::poly::Poly::var(x, 1);
        let lhs = xp.add(&one).unwrap().mul(&xp.sub(&one).unwrap()).unwrap();
        let rhs = xp.pow(2).unwrap().sub(&one).unwrap();
        let claim = "(x+1)(x-1) = x^2-1";
        let parsed = crate::parser::parse(claim).unwrap();
        let lhs_display = crate::normalize::canon(&parsed.claim.lhs);
        let rhs_display = crate::normalize::canon(&parsed.claim.rhs);
        let mut t = crate::algebra_trace::trace_polynomial_identity(
            claim, &lhs_display, &rhs_display, &lhs, &rhs, &vt,
        );
        t.steps[1].output_ast = "(x+1) - (x^2-1) = 123".to_string();
        t.steps[1].hash = t.steps[1].compute_hash();
        for i in 2..t.steps.len() {
            t.steps[i].prev_hash = t.steps[i - 1].hash.clone();
            t.steps[i].hash = t.steps[i].compute_hash();
        }
        let (ok, report) = t.verified_replay();
        assert!(!ok, "重新计算哈希也不能掩盖数学篡改：{}", report.join("; "));
    }

    #[test]
    fn nonzero_replay_is_not_reported_as_a_counterexample() {
        let mut vt = crate::poly::VarTable::new();
        let x = vt.free("x");
        let lhs = crate::poly::Poly::var(x, 1).pow(2).unwrap();
        let rhs = crate::poly::Poly::var(x, 1);
        let claim = "x^2 = x";
        let parsed = crate::parser::parse(claim).unwrap();
        let lhs_display = crate::normalize::canon(&parsed.claim.lhs);
        let rhs_display = crate::normalize::canon(&parsed.claim.rhs);
        let trace = crate::algebra_trace::trace_polynomial_identity(
            claim, &lhs_display, &rhs_display, &lhs, &rhs, &vt,
        );
        let (ok, report) = trace.verified_replay();
        assert!(ok, "支持的多项式差值应能重算：{}", report.join("; "));
        assert!(trace.steps[3].rule_id == "nonzero_difference");
        assert!(report.iter().any(|line| line.contains("不构成") && line.contains("REFUTED")));
    }

    #[test]
    fn verified_replay_checks_exact_constant_inequality_without_promoting_verdict() {
        let true_trace = generated_trace("1 + 1 <= 3");
        let (ok, report) = true_trace.verified_replay();
        assert!(ok, "常数不等式应能精确重放：{}", report.join("; "));
        assert!(true_trace.steps[3].rule_id == "constant_relation_true");
        assert!(true_trace.verdict.is_empty(), "轨迹重放不能自行写入最终 verdict");

        let false_trace = generated_trace("3 < 2");
        let (ok, report) = false_trace.verified_replay();
        assert!(ok, "常数假不等式的比较本身应能精确重放：{}", report.join("; "));
        assert_eq!(false_trace.steps[3].rule_id, "constant_relation_false");
        assert!(false_trace.verdict.is_empty(), "比较结果不能伪造或升级 verdict 字段");
        assert!(report.iter().any(|line| line.contains("不成立")));
        assert!(!report.iter().any(|line| line.contains("REFUTED")));
    }

    #[test]
    fn verified_replay_keeps_nonconstant_inequality_unsupported() {
        let trace = generated_trace("x^2 >= 0");
        let (ok, report) = trace.verified_replay();
        assert!(!ok, "非线性不等式不能只凭非零差声称已重放真假");
        assert!(report.iter().any(|line| line.contains("仅支持经精确化简后的常数差")));
        assert!(trace.verdict.is_empty());
    }

    #[test]
    fn verified_replay_rejects_rehashed_constant_relation_tampering() {
        let mut trace = generated_trace("1 + 1 <= 3");
        trace.steps[3].output_ast = "常数差 2 <= 0 → 不成立".to_string();
        trace.steps[3].hash = trace.steps[3].compute_hash();
        let (ok, report) = trace.verified_replay();
        assert!(!ok, "即使重新计算哈希，也不能伪造不等式比较：{}", report.join("; "));
    }

    #[test]
    fn trace_detects_tampering() {
        let mut t = Trace::new("a = a");
        t.push(
            TraceKind::Computation, "identity", "a", "a", "refl",
            vec![], "自反性 a = a", vec![],
        );
        // 篡改输出
        t.steps[0].output_ast = "b".to_string();
        let (ok, _) = t.replay_verify();
        assert!(!ok, "篡改后应被重放检测出来");
    }

    #[test]
    fn trace_detects_broken_chain() {
        let mut t = Trace::new("a = a");
        t.push(TraceKind::Computation, "id1", "a", "a", "r1", vec![], "c1", vec![]);
        t.push(TraceKind::Proof, "id2", "a", "a", "r2", vec![], "c2", vec![0]);
        // 断链
        t.steps[1].prev_hash = "0000".to_string();
        let (ok, _) = t.replay_verify();
        assert!(!ok, "断链应被检测");
    }

    #[test]
    fn trace_binds_claim_to_genesis() {
        let mut t = Trace::new("a = a");
        t.push(TraceKind::Computation, "identity", "a", "a", "refl",
            vec![], "自反性", vec![]);
        t.claim = "a = b".to_string();
        let (ok, _) = t.replay_verify();
        assert!(!ok, "修改命题后链头必须失配");
    }

    #[test]
    fn kind_separation() {
        assert_ne!(TraceKind::Computation.name(), TraceKind::Proof.name());
    }
}
