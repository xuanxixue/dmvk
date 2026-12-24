//! DMVK —— Deterministic Mathematical Verification Kernel
//!
//! 可信计算基（TCB）分层：
//!   基础层：bigint / rational / sha256   —— 精确算术与摘要
//!   表示层：ast / parser                 —— 统一数学中间表示（Math IR）
//!   语义层：poly / normalize / domain    —— 规范化、定义域约束
//!   判定层：kernel                       —— 唯一有权产出 Verdict 的模块
//!   证据层：cert / ledger                —— 证书与只追加审计链
//!   外部层：lean                         —— 独立形式化内核复核
//!
//! 规则：AI 只能提交输入字符串；Verdict 只能由 kernel 产出；内核不调用任何 AI 模型。

pub mod algebra_trace;
pub mod analysis;
pub mod ast;
pub mod bigint;
pub mod calculus;
pub mod cert;
pub mod domain;
pub mod interval;
pub mod json;
pub mod kernel;
pub mod mcp;
pub mod matrix;
pub mod lean;
pub mod normalize;
pub mod numbertheory;
pub mod parser;
pub mod poly;
pub mod prooftrace;
pub mod psatz;
pub mod rational;
pub mod refute;
pub mod risch;
pub mod server;
pub mod sha256;
pub mod sos;
pub mod units;

pub use cert::now_iso;
