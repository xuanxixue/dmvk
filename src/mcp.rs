//! MCP Server（Model Context Protocol）—— stdio 上的 JSON-RPC 2.0。
//!
//! 安全边界：
//!   - AI 只能提交**输入字符串**；没有任何工具接受"结论""状态""证书"参数。
//!   - Verdict 只能由 `kernel::verify` 产出；本模块不重算、不改写判定结果。
//!   - 审计链只追加；没有删除、修改、重置工具。
//!   - 所有工具调用都会写入只追加账本（除只读查询类）。
//!
//! 协议：每行一条 JSON 消息。响应只写 stdout；诊断信息写 stderr。

use crate::cert::Ledger;
use crate::json::{self, Json};
use crate::kernel::{self, Options, Verdict};
use crate::parser;
use crate::refute;
use std::io::{self, BufRead, Write};
use std::path::PathBuf;

const VERSION: &str = "0.2.0";
const PROTOCOL: &str = "2024-11-05";

fn ledger_path() -> PathBuf {
    if let Ok(p) = std::env::var("DMVK_LEDGER") {
        return PathBuf::from(p);
    }
    let mut p = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    p.push("dmvk-ledger.jsonl");
    p
}

fn opts_from(v: Option<&Json>) -> Options {
    let use_lean = v.and_then(|a| a.get("use_lean"))
        .and_then(|x| x.as_bool())
        .unwrap_or(true);
    let max_points = v.and_then(|a| a.get("max_points"))
        .and_then(|x| x.as_str())
        .and_then(|x| x.parse::<usize>().ok())
        .unwrap_or(4000)
        .min(50000);
    Options { use_lean, max_points }
}

/// 工具清单。描述中明确"不接受结论参数"。
fn tools() -> Vec<Json> {
    vec![
        json::obj(vec![
            ("name", json::s("dmvk_verify")),
            ("description", json::s(
                "验证一条数学命题。只接受输入字符串；结论由可信内核独立产出，\
                 不接受任何'结论/状态/证书'参数。返回 PROVEN/EXACT/CERTIFIED/REFUTED/\
                 CONDITIONAL/UNKNOWN/INVALID 之一及可复核证书。\
                 找不到反例绝不等于证明成立；代数相等但定义域不同会降级为 CONDITIONAL。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("input", json::obj(vec![
                        ("type", json::s("string")),
                        ("description", json::s("命题，如 sin(x)^2+cos(x)^2 = 1；可带 where 约束")),
                    ])),
                    ("use_lean", json::obj(vec![
                        ("type", json::s("boolean")),
                        ("description", json::s("是否调用 Lean 4 独立内核复核，默认 true")),
                    ])),
                    ("max_points", json::obj(vec![
                        ("type", json::s("string")),
                        ("description", json::s("反例搜索最大点数，默认 4000，上限 50000")),
                    ])),
                ])),
                ("required", Json::Arr(vec![json::s("input")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_verify_batch")),
            ("description", json::s(
                "批量验证多条命题。每条独立判定、独立写审计链；\
                 不设'批量结论'参数，AI 无法覆盖任何一条的判定结果。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("inputs", Json::Obj(vec![
                        ("type".to_string(), json::s("array")),
                        ("items".to_string(), json::obj(vec![("type", json::s("string"))])),
                    ])),
                    ("use_lean", json::obj(vec![
                        ("type", json::s("boolean")),
                        ("description", json::s("默认 true")),
                    ])),
                ])),
                ("required", Json::Arr(vec![json::s("inputs")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_refute")),
            ("description", json::s(
                "只对全称命题做反例搜索。返回严格反例或明确报告未找到；\
                 未找到反例不构成证明。反例点的取值区间严格不含 0。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("input", json::obj(vec![("type", json::s("string"))])),
                ])),
                ("required", Json::Arr(vec![json::s("input")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_ledger")),
            ("description", json::s("只读查询只追加审计链的最近记录（含哈希链校验状态）")),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("last", json::obj(vec![
                        ("type", json::s("string")),
                        ("description", json::s("返回最近 N 条，默认 20，上限 200")),
                    ])),
                ])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_audit")),
            ("description", json::s(
                "全量校验审计链：逐条重算 SHA-256，检查前驱哈希与序号连续性。\
                 任何删行、改行、重排都会被检出。"
            )),
            ("inputSchema", json::obj(vec![("type", json::s("object"))])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_lean_probe")),
            ("description", json::s("探测 Lean 4 内核是否可用及其版本")),
            ("inputSchema", json::obj(vec![("type", json::s("object"))])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_derive")),
            ("description", json::s(
                "符号微分：偏导、高阶导、梯度、Hessian、Taylor 展开。                 一阶多项式导数会附带可重放计算轨迹；导数结果仍是 Math IR，可再用 dmvk_verify 独立验证。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("input", json::obj(vec![("type", json::s("string"))])),
                    ("var", json::obj(vec![("type", json::s("string"))])),
                    ("order", json::obj(vec![("type", json::s("string"))])),
                ])),
                ("required", Json::Arr(vec![json::s("input"), json::s("var")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_matrix")),
            ("description", json::s(
                "精确有理矩阵运算：行列式、秩、RREF、逆、线性方程组、特征多项式、                 矩阵乘加、迹。全部在 Q 上进行，无浮点误差。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("op", json::s("det | rank | rref | inverse | solve | charpoly | mul | add | trace")),
                    ("a", json::s("矩阵，如 [[1,2],[3,4]] 或 1,2;3,4")),
                    ("b", json::s("第二个矩阵（mul/add 时需要）")),
                    ("vector", json::s("方程组右端，如 5,10")),
                ])),
                ("required", Json::Arr(vec![json::s("op"), json::s("a")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_solve")),
            ("description", json::s(
                "方程与分析：多项式有理根、极限（洛必达）、符号积分、有限求和。积分返回导数精确复核的可复核证书；不支持时明确返回 UNKNOWN，积分实现不是通用 Risch 算法。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("op", json::s("roots | limit | integrate | sum")),
                    ("input", json::s("数学表达式")),
                    ("var", json::s("变量名")),
                    ("point", json::s("极限点（有理数字符串）")),
                    ("from", json::s("求和起点")),
                    ("to", json::s("求和终点")),
                ])),
                ("required", Json::Arr(vec![json::s("op"), json::s("input"), json::s("var")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_number")),
            ("description", json::s("数论：素性测试、因数分解、欧拉函数、模幂、模逆、阶乘、二项式系数")),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("op", json::s("report | prime | factor | phi | modpow | modinv | factorial | binomial")),
                    ("n", json::s("整数")),
                    ("m", json::s("第二整数（模数/参数）")),
                ])),
                ("required", Json::Arr(vec![json::s("op"), json::s("n")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_dimensions")),
            ("description", json::s(
                "量纲一致性检查。可拦住'E=m*v'这类数学恒等但物理错误的公式。                 基本要求 sin/exp/ln 参数无量纲，加减两侧量纲相同。"
            )),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("input", json::s("命题（等式；若不提供则用 lhs/rhs）")),
                    ("lhs", json::s("左式")),
                    ("rhs", json::s("右式")),
                    ("dims", json::s("变量量纲映射，如 {m:'M', v:'L/T'}")),
                ])),
                ("required", Json::Arr(vec![json::s("dims")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_cert_latex")),
            ("description", json::s("验证命题并输出可直接粘入论文附录的 LaTeX 证书")),
            ("inputSchema", json::obj(vec![
                ("type", json::s("object")),
                ("properties", json::obj(vec![
                    ("input", json::obj(vec![("type", json::s("string"))])),
                ])),
                ("required", Json::Arr(vec![json::s("input")])),
            ])),
        ]),
        json::obj(vec![
            ("name", json::s("dmvk_capabilities")),
            ("description", json::s(
                "返回 DMVK 的能力边界与诚实性规则：支持的数学领域、\
                 结论语义、定义域处理原则、已知限制。调用验证前建议先读取。"
            )),
            ("inputSchema", json::obj(vec![("type", json::s("object"))])),
        ]),
    ]
}

/// 启动 stdio 循环
pub fn serve_stdio() -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(e) => {
                eprintln!("[dmvk-mcp] 读取输入失败：{}", e);
                break;
            }
        };
        if line.trim().is_empty() {
            continue;
        }
        let req = match json::parse(&line) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("[dmvk-mcp] 非法 JSON：{}", e);
                // 无法取得 id，发一条 broadcast 风格错误
                let resp = error_response(Json::Null, -32700, &format!("Parse error: {}", e));
                writeln!(out, "{}", resp.dump()).ok();
                out.flush().ok();
                continue;
            }
        };

        let id = req.get("id").cloned().unwrap_or(Json::Null);
        let method = req.string("method").unwrap_or_default();
        let is_notification = req.get("id").is_none();

        let result = dispatch(&method, req.get("params"));
        if is_notification {
            // 通知不回复
            continue;
        }
        let resp = match result {
            Ok(r) => json::obj(vec![
                ("jsonrpc", json::s("2.0")),
                ("id", id),
                ("result", r),
            ]),
            Err((code, msg)) => error_response(id, code, &msg),
        };
        if writeln!(out, "{}", resp.dump()).is_err() || out.flush().is_err() {
            break;
        }
    }
    Ok(())
}

/// 处理一条 JSON-RPC 2.0 消息（供 HTTP/JSON 端点复用，与 stdio 同一 dispatch）。
/// 输入已是 UTF-8 文本消息；通知返回 Ok(None)。返回值为响应 JSON 字符串。
pub fn handle_message_text(text: &str) -> Result<Option<String>, String> {
    let req = json::parse(text)?;
    let id = req.get("id").cloned().unwrap_or(Json::Null);
    let method = req.string("method").unwrap_or_default();
    let is_notification = req.get("id").is_none();
    if is_notification {
        return Ok(None);
    }
    let resp = match dispatch(&method, req.get("params")) {
        Ok(r) => json::obj(vec![
            ("jsonrpc", json::s("2.0")),
            ("id", id),
            ("result", r),
        ]),
        Err((code, msg)) => error_response(id, code, &msg),
    };
    Ok(Some(resp.dump()))
}

/// 处理一批（JSON 数组）JSON-RPC 消息，返回响应 JSON 数组字符串。
pub fn handle_batch_text(text: &str) -> Result<String, String> {
    let v = json::parse(text)?;
    let arr = match v.as_array() {
        Some(a) => a.clone(),
        None => return Ok(handle_message_text(text)?.unwrap_or_default()),
    };
    let mut out = Vec::new();
    for item in &arr {
        if let Some(r) = handle_message_text(&item.dump())? {
            out.push(r);
        }
    }
    Ok(format!("[{}]", out.join(",")))
}

fn error_response(id: Json, code: i32, msg: &str) -> Json {
    json::obj(vec![
        ("jsonrpc", json::s("2.0")),
        ("id", id),
        ("error", json::obj(vec![
            ("code", Json::Num(code.to_string())),
            ("message", json::s(msg)),
        ])),
    ])
}

fn dispatch(method: &str, params: Option<&Json>) -> Result<Json, (i32, String)> {
    match method {
        "initialize" => {
            let version = params
                .and_then(|p| p.string("protocolVersion"))
                .unwrap_or_else(|| PROTOCOL.to_string());
            Ok(json::obj(vec![
                ("protocolVersion", json::s(&version)),
                ("capabilities", json::obj(vec![
                    ("tools", json::obj(vec![])),
                    ("resources", json::obj(vec![])),
                ])),
                ("serverInfo", json::obj(vec![
                    ("name", json::s("dmvk")),
                    ("version", json::s(VERSION)),
                ])),
                ("instructions", json::s(
                    "DMVK 是可信数学验证内核。你只能提交命题字符串；\
                     结论由内核独占产出。切勿在输入中声明或暗示期望的结论——\
                     内核会忽略此类文本。建议先调用 dmvk_capabilities 了解能力边界。"
                )),
            ]))
        }
        "ping" => Ok(json::obj(vec![])),
        "tools/list" => Ok(json::obj(vec![("tools", Json::Arr(tools()))])),
        "resources/list" => Ok(json::obj(vec![
            ("resources", Json::Arr(vec![
                json::obj(vec![
                    ("uri", json::s("dmvk://health")),
                    ("name", json::s("DMVK 运行状态")),
                    ("description", json::s("内核版本、Lean 可用性、审计记录数")),
                    ("mimeType", json::s("application/json")),
                ]),
                json::obj(vec![
                    ("uri", json::s("dmvk://spec")),
                    ("name", json::s("DMVK 能力与诚实性规格")),
                    ("description", json::s("结论语义、数学覆盖、已知限制")),
                    ("mimeType", json::s("application/json")),
                ]),
                json::obj(vec![
                    ("uri", json::s("dmvk://ledger")),
                    ("name", json::s("只追加审计链")),
                    ("description", json::s("最近 50 条证据记录")),
                    ("mimeType", json::s("application/json")),
                ]),
            ])),
        ])),
        "resources/read" => {
            let uri = params
                .and_then(|p| p.string("uri"))
                .ok_or((-32602, "缺少 uri".to_string()))?;
            let text = match uri.as_str() {
                "dmvk://health" => json::obj(vec![
                    ("kernel", json::s("DMVK ")),
                    ("version", json::s(VERSION)),
                    ("lean", json::s(&crate::lean::probe())),
                    ("ledger", json::s(&ledger_path().to_string_lossy())),
                ]).dump(),
                "dmvk://spec" => capabilities_json().dump(),
                "dmvk://ledger" => ledger_json(50).dump(),
                _ => return Err((-32602, format!("未知资源：{}", uri))),
            };
            Ok(json::obj(vec![
                ("contents", Json::Arr(vec![json::obj(vec![
                    ("uri", json::s(&uri)),
                    ("mimeType", json::s("application/json")),
                    ("text", json::s(&text)),
                ])])),
            ]))
        }
        "tools/call" => {
            let name = params
                .and_then(|p| p.string("name"))
                .ok_or((-32602, "缺少工具名".to_string()))?;
            let args = params.and_then(|p| p.get("arguments"));
            call_tool(&name, args)
        }
        _ => Err((-32601, format!("Method not found: {}", method))),
    }
}

fn call_tool(name: &str, args: Option<&Json>) -> Result<Json, (i32, String)> {
    let text: String;
    let mut is_error = false;
    let structured: Json;

    match name {
        "dmvk_capabilities" => {
            structured = capabilities_json();
            text = format!("DMVK 能力边界：\n{}", pretty(&structured, 0));
        }

        "dmvk_verify" => {
            let input = args
                .and_then(|a| a.string("input"))
                .ok_or((-32602, "缺少 input".to_string()))?;
            if input.len() > parser::MAX_INPUT_BYTES {
                return tool_error("输入超过长度上限");
            }
            let opts = opts_from(args);
            let rep = kernel::verify(&input, &opts);
            let fp = rep.cert.fingerprint();
            let rec = append_record(&input, rep.verdict, &fp);
            structured = json::obj(vec![
                ("verdict", json::s(rep.verdict.name())),
                ("headline", json::s(&rep.headline)),
                ("claim", json::s(&rep.cert.claim)),
                ("kind", json::s(rep.cert.kind.name())),
                ("certificate_fingerprint", json::s(&fp)),
                ("certificate", json::parse(&rep.cert.to_json()).unwrap_or(Json::Null)),
                ("audit_record", rec),
            ]);
            text = format!(
                "[{}] {}\n命题: {}\n证书指纹: {}",
                rep.verdict.name(),
                rep.headline,
                input,
                fp
            );
        }

        "dmvk_verify_batch" => {
            let inputs = args
                .and_then(|a| a.get("inputs"))
                .and_then(|v| v.as_array())
                .ok_or((-32602, "inputs 必须是数组".to_string()))?;
            if inputs.len() > 50 {
                return tool_error("单次批量最多 50 条");
            }
            let use_lean = args.and_then(|a| a.get("use_lean"))
                .and_then(|v| v.as_bool()).unwrap_or(false);
            let opts = Options { use_lean, max_points: 2000 };
            let mut results = Vec::new();
            let mut lines = Vec::new();
            for v in inputs {
                let input = match v.as_str() {
                    Some(s) => s,
                    None => {
                        lines.push("[INVALID] 非字符串条目".to_string());
                        results.push(json::obj(vec![
                            ("verdict", json::s("INVALID")),
                            ("error", json::s("非字符串条目")),
                        ]));
                        continue;
                    }
                };
                let rep = kernel::verify(input, &opts);
                let fp = rep.cert.fingerprint();
                append_record(input, rep.verdict, &fp);
                lines.push(format!("[{}] {} → {}", rep.verdict.name(), input, fp));
                results.push(json::obj(vec![
                    ("input", json::s(input)),
                    ("verdict", json::s(rep.verdict.name())),
                    ("headline", json::s(&rep.headline)),
                    ("certificate_fingerprint", json::s(&fp)),
                ]));
            }
            structured = json::obj(vec![("results", Json::Arr(results))]);
            text = lines.join("\n");
        }

        "dmvk_refute" => {
            let input = args
                .and_then(|a| a.string("input"))
                .ok_or((-32602, "缺少 input".to_string()))?;
            let parsed = match parser::parse(&input) {
                Ok(p) => p,
                Err(e) => return tool_error(&format!("输入非法：{}", e)),
            };
            let diff = crate::ast::Expr::sub(
                parsed.claim.lhs.clone(),
                parsed.claim.rhs.clone(),
            );
            match refute::search_violation(&parsed.claim, &parsed.ctx, 4000) {
                Ok(Some(f)) => {
                    let asg: Vec<Json> = f
                        .assignment
                        .iter()
                        .map(|(k, v)| json::obj(vec![
                            ("var", json::s(k)),
                            ("value", json::s(&v.to_string())),
                        ]))
                        .collect();
                    structured = json::obj(vec![
                        ("found", json::b(true)),
                        ("assignment", Json::Arr(asg)),
                        ("lhs_interval", Json::Arr(vec![
                            json::s(&f.lhs.lo.to_string()),
                            json::s(&f.lhs.hi.to_string()),
                        ])),
                        ("rhs_interval", Json::Arr(vec![
                            json::s(&f.rhs.lo.to_string()),
                            json::s(&f.rhs.hi.to_string()),
                        ])),
                        ("diff_interval", Json::Arr(vec![
                            json::s(&f.diff.lo.to_string()),
                            json::s(&f.diff.hi.to_string()),
                        ])),
                    ]);
                    text = format!("找到严格反例：{}", f.assignment.iter()
                        .map(|(k, v)| format!("{}={}", k, v))
                        .collect::<Vec<_>>().join(", "));
                    let _ = diff;
                }
                Ok(None) => {
                    structured = json::obj(vec![
                        ("found", json::b(false)),
                        ("note", json::s("搜索范围内未找到反例；这不构成证明")),
                    ]);
                    text = "未找到反例（不等于命题成立）".to_string();
                }
                Err(e) => return tool_error(&e),
            }
        }

        "dmvk_derive" => {
            let input = args.and_then(|a| a.string("input"))
                .ok_or((-32602, "缺少 input".to_string()))?;
            let var = args.and_then(|a| a.string("var"))
                .ok_or((-32602, "缺少 var".to_string()))?;
            let order = args.and_then(|a| a.string("order"))
                .and_then(|v| v.parse::<u32>().ok())
                .unwrap_or(1).min(8);
            let parsed = parser::parse(&format!("{} = 0", input))
                .map_err(|e| (-32000, e))?;
            let d = crate::calculus::diff_n(&parsed.claim.lhs, &var, order)
                .map_err(|e| (-32000, e))?;
            let mut fields = vec![
                ("variable", json::s(&var)),
                ("order", json::s(&order.to_string())),
                ("derivative", json::s(&d.expr.to_string())),
                ("conditions", Json::Arr(d.conditions.iter().map(|x| json::s(x)).collect())),
            ];
            if order == 1 {
                if let Ok(trace) = crate::algebra_trace::trace_polynomial_derivative(&input, &var) {
                    let (replayed, report) = trace.verified_replay();
                    fields.push(("math_replay_ok", json::b(replayed)));
                    fields.push(("math_replay_report", Json::Arr(report.iter().map(|line| json::s(line)).collect())));
                    fields.push(("trace", json::parse(&trace.to_json()).unwrap_or(Json::Null)));
                }
            }
            structured = json::obj(fields);
            text = format!("∂^{}({})/∂{}^{} = {}", order, input, var, order, d.expr);
        }

        "dmvk_matrix" => {
            let op = args.and_then(|a| a.string("op"))
                .ok_or((-32602, "缺少 op".to_string()))?;
            let ma = args.and_then(|a| a.string("a"))
                .ok_or((-32602, "缺少 a".to_string()))?;
            let a = crate::matrix::parse_matrix(&ma).map_err(|e| (-32000, e))?;
            let result: Result<Json, String> = match op.as_str() {
                "det" => a.det().map(|v| json::obj(vec![("det", json::s(&v.to_string()))])),
                "rank" => Ok(json::obj(vec![("rank", json::s(&a.rank().to_string()))])),
                "trace" => a.trace().map(|v| json::obj(vec![("trace", json::s(&v.to_string()))])),
                "rref" => {
                    let (r, p) = a.rref();
                    Ok(json::obj(vec![
                        ("rref", json::s(&format!("{:?}", r))),
                        ("pivots", Json::Arr(p.iter().map(|x| Json::Num(x.to_string())).collect())),
                    ]))
                }
                "inverse" => a.inverse().map(|v| json::obj(vec![("inverse", json::s(&format!("{:?}", v)))])),
                "charpoly" => a.char_poly().map(|c| json::obj(vec![
                    ("coefficients_asc", Json::Arr(c.iter().map(|x| json::s(&x.to_string())).collect())),
                ])),
                "mul" | "add" => {
                    let mb = args.and_then(|a| a.string("b"))
                        .ok_or((-32000, "缺少 b".to_string()))?;
                    let b = crate::matrix::parse_matrix(&mb).map_err(|e| (-32000, e))?;
                    let r = if op == "mul" { a.mul(&b) } else { a.add(&b) }.map_err(|e| (-32000, e))?;
                    Ok(json::obj(vec![("result", json::s(&format!("{:?}", r)))]))
                }
                "solve" => {
                    let v = args.and_then(|a| a.string("vector"))
                        .ok_or((-32000, "缺少 vector".to_string()))?;
                    let rhs: Result<Vec<crate::rational::Rational>, String> = v.split(',')
                        .map(|x| crate::rational::Rational::from_dec_str(x.trim())
                            .ok_or_else(|| format!("非法有理数 {}", x)))
                        .collect();
                    let rhs = rhs.map_err(|e| (-32000, e))?;
                    let x = a.solve(&rhs).map_err(|e| (-32000, e))?;
                    Ok(json::obj(vec![
                        ("solution", Json::Arr(x.iter().map(|q| json::s(&q.to_string())).collect())),
                    ]))
                }
                _ => Err(format!("未知矩阵运算：{}", op)),
            };
            structured = result.map_err(|e| (-32000, e))?;
            text = format!("矩阵 {} 结果：{}", op, structured.dump());
        }

        "dmvk_solve" => {
            let op = args.and_then(|a| a.string("op"))
                .ok_or((-32602, "缺少 op".to_string()))?;
            let input = args.and_then(|a| a.string("input"))
                .ok_or((-32602, "缺少 input".to_string()))?;
            let var = args.and_then(|a| a.string("var"))
                .ok_or((-32602, "缺少 var".to_string()))?;
            let parsed = parser::parse(&format!("{} = 0", input)).map_err(|e| (-32000, e))?;
            let e = parsed.claim.lhs;
            structured = match op.as_str() {
                "roots" => {
                    let roots = crate::analysis::solve_polynomial(&e, &var)
                        .map_err(|x| (-32000, x))?;
                    json::obj(vec![
                        ("roots", Json::Arr(roots.iter().map(|q| json::s(&q.to_string())).collect())),
                    ])
                }
                "limit" => {
                    let p = args.and_then(|a| a.string("point"))
                        .ok_or((-32602, "缺少 point".to_string()))?;
                    let q = crate::rational::Rational::from_dec_str(&p)
                        .ok_or((-32602, "point 不是有理数".to_string()))?;
                    match crate::analysis::limit(&e, &var, &q) {
                        crate::analysis::LimitResult::Value(v) => json::obj(vec![
                            ("limit", json::s(&v.to_string())),
                        ]),
                        crate::analysis::LimitResult::Infinite(pos) => json::obj(vec![
                            ("limit", json::s(if pos { "+infinity" } else { "-infinity" })),
                        ]),
                        crate::analysis::LimitResult::Unknown(m) => json::obj(vec![
                            ("limit", json::s("UNKNOWN")),
                            ("reason", json::s(&m)),
                        ]),
                    }
                }
                "integrate" => match crate::analysis::integrate_certified(&e, &var) {
                    Ok(result) => json::obj(vec![
                        ("integral", json::s(&result.antiderivative.to_string())),
                        ("verified", json::b(true)),
                        ("certificate", json::parse(&result.certificate.to_json()).unwrap_or(Json::Null)),
                        ("scope", json::s("基本积分规则与受限单变量有理函数；不是通用 Risch 算法")),
                    ]),
                    Err(_) => json::obj(vec![
                        ("integral", json::s("UNKNOWN")),
                        ("verified", json::b(false)),
                        ("note", json::s("当前支持范围内未能生成并复核原函数")),
                    ]),
                },
                "sum" => {
                    let from = args.and_then(|a| a.string("from"))
                        .and_then(|v| v.parse::<i64>().ok()).unwrap_or(1);
                    let to = args.and_then(|a| a.string("to"))
                        .and_then(|v| v.parse::<i64>().ok()).unwrap_or(10);
                    let v = crate::analysis::finite_sum(&e, &var, from, to)
                        .map_err(|x| (-32000, x))?;
                    json::obj(vec![("sum", json::s(&v.to_string()))])
                }
                _ => return tool_error(&format!("未知求解运算：{}", op)),
            };
            text = format!("{}: {}", op, structured.dump());
        }

        "dmvk_number" => {
            let op = args.and_then(|a| a.string("op"))
                .ok_or((-32602, "缺少 op".to_string()))?;
            let ns = args.and_then(|a| a.string("n"))
                .ok_or((-32602, "缺少 n".to_string()))?;
            let n = crate::bigint::BigInt::from_dec_str(&ns)
                .ok_or((-32000, "n 不是整数".to_string()))?;
            structured = match op.as_str() {
                "report" => {
                    let r = crate::numbertheory::number_theory_report(&n)
                        .map_err(|x| (-32000, x))?;
                    Json::Obj(r.into_iter().map(|(k, v)| (k, json::s(&v))).collect())
                }
                "prime" => {
                    let p = crate::numbertheory::is_prime(&n);
                    json::obj(vec![
                        ("prime", json::b(p.is_prime)),
                        ("deterministic", json::b(p.deterministic)),
                    ])
                }
                "factor" => {
                    let f = crate::numbertheory::factorize(&n).map_err(|x| (-32000, x))?;
                    json::obj(vec![
                        ("factors", Json::Arr(f.iter().map(|x| json::s(&x.to_string())).collect())),
                    ])
                }
                "phi" => {
                    let v = crate::numbertheory::totient(&n).map_err(|x| (-32000, x))?;
                    json::obj(vec![("phi", json::s(&v.to_string()))])
                }
                "modpow" | "modinv" => {
                    let ms = args.and_then(|a| a.string("m"))
                        .ok_or((-32602, "缺少 m".to_string()))?;
                    let m = crate::bigint::BigInt::from_dec_str(&ms)
                        .ok_or((-32602, "m 不是整数".to_string()))?;
                    if op == "modpow" {
                        let v = crate::numbertheory::mod_pow(&n, &m, &crate::bigint::BigInt::from_i64(1000000007));
                        json::obj(vec![("modpow", json::s(&v.to_string()))])
                    } else {
                        let v = crate::numbertheory::mod_inv(&n, &m).map_err(|x| (-32000, x))?;
                        json::obj(vec![("modinv", json::s(&v.to_string()))])
                    }
                }
                "factorial" | "binomial" => {
                    let k = args.and_then(|a| a.string("m"))
                        .and_then(|v| v.parse::<usize>().ok()).unwrap_or(0);
                    let nv = n.to_i64().unwrap_or(0).max(0) as usize;
                    let v = if op == "factorial" {
                        crate::numbertheory::factorial(nv)
                    } else {
                        crate::numbertheory::binomial(nv, k)
                    }.map_err(|x| (-32000, x))?;
                    json::obj(vec![("value", json::s(&v.to_string()))])
                }
                _ => return tool_error(&format!("未知数论运算：{}", op)),
            };
            text = format!("数论 {}: {}", op, structured.dump());
        }

        "dmvk_dimensions" => {
            let dims_json = args.and_then(|a| a.get("dims"))
                .ok_or((-32602, "缺少 dims".to_string()))?;
            let mut denv = crate::units::DimEnv::new();
            if let Json::Obj(pairs) = dims_json {
                for (k, v) in pairs {
                    if let Some(ds) = v.as_str() {
                        let d = crate::units::parse_dim(ds).map_err(|x| (-32000, x))?;
                        denv.declare(k, d);
                    }
                }
            }
            let (l, r) = if let Some(input) = args.and_then(|a| a.string("input")) {
                let p = parser::parse(&input).map_err(|e| (-32000, e))?;
                (p.claim.lhs, p.claim.rhs)
            } else {
                let ls = args.and_then(|a| a.string("lhs"))
                    .ok_or((-32602, "缺少 lhs".to_string()))?;
                let rs = args.and_then(|a| a.string("rhs"))
                    .ok_or((-32602, "缺少 rhs".to_string()))?;
                let pl = parser::parse(&format!("{} = 0", ls)).map_err(|e| (-32000, e))?;
                let pr = parser::parse(&format!("{} = 0", rs)).map_err(|e| (-32000, e))?;
                (pl.claim.lhs, pr.claim.lhs)
            };
            let chk = crate::units::check_equation(&l, &r, &denv)
                .map_err(|x| (-32000, x))?;
            structured = json::obj(vec![
                ("ok", json::b(chk.ok)),
                ("lhs_dimension", json::s(&crate::units::dim_to_string(&chk.lhs_dim))),
                ("rhs_dimension", json::s(&crate::units::dim_to_string(&chk.rhs_dim))),
                ("message", json::s(&chk.message)),
            ]);
            text = chk.message;
            is_error = !chk.ok;
        }

        "dmvk_cert_latex" => {
            let input = args.and_then(|a| a.string("input"))
                .ok_or((-32602, "缺少 input".to_string()))?;
            let rep = kernel::verify(&input, &Options { use_lean: false, max_points: 3000 });
            structured = json::obj(vec![
                ("latex", json::s(&rep.cert.to_latex())),
                ("verdict", json::s(rep.verdict.name())),
                ("fingerprint", json::s(&rep.cert.fingerprint())),
            ]);
            text = rep.cert.to_latex();
        }

        "dmvk_ledger" => {
            let n = args
                .and_then(|a| a.string("last"))
                .and_then(|v| v.parse::<usize>().ok())
                .unwrap_or(20)
                .min(200);
            structured = ledger_json(n);
            text = format!("审计链最近 {} 条：{}", n, structured.dump());
        }

        "dmvk_audit" => {
            match Ledger::open(&ledger_path()) {
                Ok(lg) => match lg.verify_chain() {
                    Ok(n) => {
                        structured = json::obj(vec![
                            ("ok", json::b(true)),
                            ("records", json::s(&n.to_string())),
                            ("head", json::s(lg.head())),
                        ]);
                        text = format!("✓ 哈希链完整，共 {} 条记录，链头 {}", n, lg.head());
                    }
                    Err(e) => {
                        structured = json::obj(vec![
                            ("ok", json::b(false)),
                            ("error", json::s(&e)),
                        ]);
                        text = format!("✗ 审计链损坏：{}", e);
                        is_error = true;
                    }
                },
                Err(e) => return tool_error(&e),
            }
        }

        "dmvk_lean_probe" => {
            let v = crate::lean::probe();
            structured = json::obj(vec![("status", json::s(&v))]);
            text = format!("Lean 4: {}", v);
        }

        _ => return Err((-32602, format!("未知工具：{}", name))),
    }

    Ok(json::obj(vec![
        ("content", Json::Arr(vec![json::obj(vec![
            ("type", json::s("text")),
            ("text", json::s(&text)),
        ])])),
        ("structuredContent", structured),
        ("isError", json::b(is_error)),
    ]))
}

fn tool_error<T>(msg: &str) -> Result<T, (i32, String)> {
    Err((-32000, msg.to_string()))
}

fn append_record(input: &str, verdict: Verdict, fp: &str) -> Json {
    match Ledger::open(&ledger_path()) {
        Ok(mut lg) => match lg.append(input, verdict.name(), fp, &crate::now_iso()) {
            Ok(r) => json::parse(&r.to_json()).unwrap_or(Json::Null),
            Err(e) => json::obj(vec![("error", json::s(&e))]),
        },
        Err(e) => json::obj(vec![("error", json::s(&e))]),
    }
}

fn ledger_json(n: usize) -> Json {
    match Ledger::open(&ledger_path()) {
        Ok(lg) => {
            let chain = match lg.verify_chain() {
                Ok(c) => json::obj(vec![("ok", json::b(true)), ("count", json::s(&c.to_string()))]),
                Err(e) => json::obj(vec![("ok", json::b(false)), ("error", json::s(&e))]),
            };
            let recs: Vec<Json> = lg.records()
                .unwrap_or_default()
                .into_iter()
                .rev()
                .take(n)
                .filter_map(|r| json::parse(&r.to_json()).ok())
                .collect();
            json::obj(vec![("chain", chain), ("records", Json::Arr(recs))])
        }
        Err(e) => json::obj(vec![("chain", json::obj(vec![
            ("ok", json::b(false)),
            ("error", json::s(&e)),
        ])), ("records", Json::Arr(vec![]))]),
    }
}

fn capabilities_json() -> Json {
    let mathlib_limit = if crate::lean::mathlib_available() {
        "Mathlib 可用：import Mathlib 探测通过；ring/norm_num/field_simp 仅用于当前 Lean 翻译器可表达的命题"
    } else {
        "Mathlib 不可用：未配置可加载构建或 import Mathlib 探测失败；不会启用 Mathlib 策略，非线性命题不冒充 PROVEN"
    };
    json::obj(vec![
        ("name", json::s("DMVK")),
        ("version", json::s(VERSION)),
        ("verdicts", Json::Arr(vec![
            json::s("PROVEN — Lean 4 内核独立检查通过"),
            json::s("EXACT — 精确运算成立且两侧定义域一致"),
            json::s("CERTIFIED — 有严格误差界或数值证书"),
            json::s("REFUTED — 有定义域内的严格反例"),
            json::s("CONDITIONAL — 仅在补充条件下成立"),
            json::s("UNKNOWN — 当前方法无法判断；不是证明"),
            json::s("INVALID — 表达式或类型不合法"),
        ])),
        ("supported", Json::Arr(vec![
            json::s("精确有理数算术（任意精度，零浮点）"),
            json::s("多元多项式与有理函数规范化"),
            json::s("三角恒等式（和角、倍角、毕达哥拉斯）"),
            json::s("指数合并 exp(a)exp(b)=exp(a+b)"),
            json::s("根式关系 sqrt(a)^2=a"),
            json::s("定义域约束提取与两侧比较"),
            json::s("严格区间算术（exp/ln/sin/cos 的 Taylor 包络，不依赖 libm）"),
            json::s("反例搜索（精确有理求值优先，区间兜底）"),
            json::s("自适应反例搜索（至多 4 个变量，有限预算内区间分支细化后精确复核候选）"),
            json::s("有限范围 SOS 非负性证书（多元二次、二元齐次四次构造及精确 Gram 复核）"),
            json::s("单变量有理函数积分子集（候选原函数求导并精确复核；不是通用 Risch 算法）"),
            json::s("SHA-256 哈希链只追加审计"),
            json::s("Lean 4 内核独立复核；Mathlib tactics 仅在运行时导入探测通过时启用"),
        ])),
        ("limits", Json::Arr(vec![
            json::s(mathlib_limit),
            json::s("SOS 自动构造覆盖受限；二元齐次四次式采用有界精确搜索，未命中不表示非非负，严格正性也不能仅由非严格 SOS 推出"),
            json::s("反例搜索有变量数与预算上限；搜索不到反例仍为 UNKNOWN"),
            json::s("有理函数积分只覆盖已支持的单变量分母分解与二次情形；不是通用 Risch 算法"),
            json::s("asin/acos/atan 等反三角函数降为独立符号，非平凡性质返回 UNKNOWN"),
            json::s("符号指数与变量作除数需要 field_simp，当前返回 UNKNOWN"),
            json::s("多变量超过 4 个时反例搜索不可用"),
            json::s("倍角系数超过 64、多项式项数超过 20000 时返回 UNKNOWN"),
            json::s("未找到反例绝不等于命题成立"),
        ])),
        ("rules", Json::Arr(vec![
            json::s("AI 只能提交输入字符串，不能提交结论或状态"),
            json::s("判定全程不调用任何 AI 模型"),
            json::s("内核零外部依赖，构建可重复"),
            json::s("每个结论附证书指纹，写入只追加哈希链"),
            json::s("代数相等但定义域不同一律 CONDITIONAL"),
        ])),
        ("syntax", json::s(
            "[var n : Int] <左式> <关系> <右式> [where <约束>, ...]\n\
             关系: = == != < <= > >=\n\
             常数: pi, e    函数: sin cos tan cot sec csc exp ln log log10 sqrt abs asin acos atan sinh cosh tanh"
        )),
    ])
}

/// 供 CLI `dmvk spec` 使用的人类可读能力规格
pub fn capabilities_public() -> String {
    pretty(&capabilities_json(), 0)
}

/// 简单的缩进 JSON 展示（用于 text 内容）
fn pretty(v: &Json, depth: usize) -> String {
    let pad = "  ".repeat(depth);
    match v {
        Json::Obj(o) => {
            let mut s = String::from("{\n");
            for (k, val) in o {
                s.push_str(&format!("{}{}: {}\n", "  ".repeat(depth + 1), k, pretty(val, depth + 1)));
            }
            s.push_str(&pad);
            s.push('}');
            s
        }
        Json::Arr(a) => {
            let mut s = String::from("[\n");
            for x in a {
                s.push_str(&format!("{}{}\n", "  ".repeat(depth + 1), pretty(x, depth + 1)));
            }
            s.push_str(&pad);
            s.push(']');
            s
        }
        _ => {
            let d = v.dump();
            if d.len() > 160 {
                format!("{}…", &d[..160])
            } else {
                d
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tools_list_shape() {
        let ts = tools();
        assert_eq!(ts.len(), 13);
        assert!(ts.iter().any(|t| t.string("name").as_deref() == Some("dmvk_verify")));
    }

    #[test]
    fn initialize_response() {
        let r = dispatch("initialize", Some(&json::parse(
            r#"{"protocolVersion":"2025-06-18"}"#
        ).unwrap())).unwrap();
        assert_eq!(r.string("protocolVersion").unwrap(), "2025-06-18");
        assert_eq!(r.get("serverInfo").unwrap().string("name").unwrap(), "dmvk");
    }

    #[test]
    fn tools_list_dispatch() {
        let r = dispatch("tools/list", None).unwrap();
        assert_eq!(r.get("tools").unwrap().as_array().unwrap().len(), 13);
    }

    #[test]
    fn unknown_method() {
        assert_eq!(dispatch("nope", None).unwrap_err().0, -32601);
    }

    #[test]
    fn verify_tool() {
        let args = json::parse(r#"{"input":"sin(x)^2+cos(x)^2 = 1","use_lean":false}"#).unwrap();
        let r = dispatch("tools/call", Some(&json::parse(&format!(
            r#"{{"name":"dmvk_verify","arguments":{}}}"#, args.dump()
        )).unwrap())).unwrap();
        let sc = r.get("structuredContent").unwrap();
        assert!(matches!(
            sc.string("verdict").as_deref(),
            Some("EXACT") | Some("PROVEN")
        ));
        assert!(!sc.get("certificate_fingerprint").unwrap().as_str().unwrap().is_empty());
    }

    #[test]
    fn verify_rejects_wrong_type() {
        let call = json::parse(r#"{"name":"dmvk_verify","arguments":{"input":123}}"#).unwrap();
        assert_eq!(dispatch("tools/call", Some(&call)).unwrap_err().0, -32602);
    }

    #[test]
    fn capabilities_exposes_limits() {
        let c = capabilities_json();
        let limits = c.get("limits").unwrap().as_array().unwrap();
        assert!(limits.iter().any(|x| x.as_str().unwrap().contains("Mathlib")));
        assert!(limits.iter().any(|x| x.as_str().unwrap().contains("不等于命题成立")));
    }

    #[test]
    fn resource_spec() {
        let p = json::parse(r#"{"uri":"dmvk://spec"}"#).unwrap();
        let r = dispatch("resources/read", Some(&p)).unwrap();
        let txt = r.get("contents").unwrap().as_array().unwrap()[0]
            .string("text").unwrap();
        assert!(txt.contains("CONDITIONAL"));
    }

    fn call(name: &str, args: &str) -> Json {
        let v = json::parse(&format!(
            r#"{{"name":"{}","arguments":{}}}"#, name, args
        )).unwrap();
        dispatch("tools/call", Some(&v)).unwrap()
    }

    #[test]
    fn derive_tool() {
        let r = call("dmvk_derive", r#"{"input":"x^3","var":"x","order":"2"}"#);
        assert_eq!(r.get("structuredContent").unwrap().string("derivative").unwrap(), "6*x");
    }

    #[test]
    fn first_order_polynomial_derivative_returns_replayable_trace() {
        let response = call("dmvk_derive", r#"{"input":"x^3+2*x*y","var":"x","order":"1"}"#);
        let structured = response.get("structuredContent").unwrap();
        assert_eq!(structured.get("math_replay_ok"), Some(&Json::Bool(true)));
        assert_eq!(structured.string("derivative").as_deref(), Some("3*x^2 + 2*y"));
        assert!(structured.get("trace").unwrap().get("steps").unwrap().as_array().unwrap().len() == 2);

        let higher_order = call("dmvk_derive", r#"{"input":"x^3","var":"x","order":"2"}"#);
        assert!(higher_order.get("structuredContent").unwrap().get("trace").is_none());
    }

    #[test]
    fn matrix_tool() {
        let r = call("dmvk_matrix", r#"{"op":"det","a":"1,2;3,4"}"#);
        assert_eq!(r.get("structuredContent").unwrap().string("det").unwrap(), "-2");
    }

    #[test]
    fn solve_tool() {
        let r = call("dmvk_solve", r#"{"op":"roots","input":"x^2-5*x+6","var":"x"}"#);
        let roots = r.get("structuredContent").unwrap().get("roots").unwrap().as_array().unwrap();
        assert_eq!(roots.len(), 2);
    }

    #[test]
    fn solve_integrate_returns_recheckable_certificate() {
        let r = call("dmvk_solve", r#"{"op":"integrate","input":"1/(x^2+1)^2","var":"x"}"#);
        let structured = r.get("structuredContent").unwrap();
        assert_eq!(structured.get("verified"), Some(&Json::Bool(true)));
        let cert = structured.get("certificate").unwrap().dump();
        crate::risch::IntegrationCertificate::from_json(&cert).unwrap().verify().unwrap();
    }

    #[test]
    fn number_tool() {
        let r = call("dmvk_number", r#"{"op":"prime","n":"17"}"#);
        assert_eq!(r.get("structuredContent").unwrap().get("prime").unwrap(), &Json::Bool(true));
    }

    #[test]
    fn dimensions_tool_detects_error() {
        let r = call("dmvk_dimensions", r#"{"lhs":"m*v","rhs":"E","dims":{"m":"M","v":"L/T","E":"M*L^2*T^-2"}}"#);
        let sc = r.get("structuredContent").unwrap();
        assert_eq!(sc.get("ok").unwrap(), &Json::Bool(false));
    }

    #[test]
    fn latex_tool() {
        let r = call("dmvk_cert_latex", r#"{"input":"x = x"}"#);
        assert!(r.get("structuredContent").unwrap().string("latex").unwrap().contains("begin"));
    }
}
