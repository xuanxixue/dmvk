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
