//! 零依赖本地 HTTP 服务。
//!
//! 只监听 127.0.0.1，提供本地界面、命题校验、轨迹、审计账本和健康检查端点。
//!   GET  /, /calculator, /proof  —— 合并界面及兼容入口
//!   GET  /calculator.html, /proof_explorer.html —— 独立兼容页面
//!   POST /verify, /trace         —— 命题校验与推导轨迹
//!   POST /integrate, /sos        —— 可复核积分与精确 SOS 证书
//!   POST /integrate/check, /sos/check —— 复核导数证书与外部 Gram 证书
//!   GET  /ledger, /health        —— 审计链与运行状态
//!
//! 不接受任何来自客户端的"结论"或"状态"字段——客户端只能提交输入字符串。

use crate::cert::Ledger;
use crate::kernel::{self, Options};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

/// 为命题生成推导轨迹并返回 JSON（与 CLI `trace` 同源，共用内核真实运算）。
/// 前端只读此 JSON，绝不反向生成结论。
fn trace_for(input: &str, use_lean: bool) -> Result<String, String> {
    let trace = crate::algebra_trace::trace_input(input, use_lean)?;
    let (ok, _report) = trace.replay_verify();
    let (math_replay_ok, math_report) = trace.verified_replay();
    Ok(format!(
        "{{\"ok\":{},\"integrity_ok\":{},\"math_replay_ok\":{},\"math_report\":{},\"trace\":{}}}",
        ok,
        ok,
        math_replay_ok,
        crate::cert::jarr(&math_report),
        trace.to_json()
    ))
}

fn parse_expression(input: &str) -> Result<crate::ast::Expr, String> {
    crate::parser::parse(&format!("{} = 0", input))
        .map(|parsed| parsed.claim.lhs)
        .map_err(|e| format!("表达式解析失败：{}", e))
}

fn integration_json(input: &str, variable: &str) -> Result<String, String> {
    if input.trim().is_empty() || input.len() > crate::parser::MAX_INPUT_BYTES {
        return Err("积分表达式为空或超过长度上限".into());
    }
    if variable.is_empty() || variable.len() > 128
        || !variable.chars().next().map(|c| c.is_ascii_alphabetic() || c == '_').unwrap_or(false)
        || !variable.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err("变量名不是受支持的标识符".into());
    }
    let expr = parse_expression(input)?;
    let result = crate::analysis::integrate_certified(&expr, variable)?;
    Ok(format!(
        "{{\"status\":\"CERTIFIED\",\"antiderivative\":{},\"verified\":true,\"certificate\":{}}}",
        crate::cert::jstr(&result.antiderivative.to_string()),
        result.certificate.to_json(),
    ))
}

fn integration_check_json(certificate: &str) -> Result<String, String> {
    let parsed = crate::risch::IntegrationCertificate::from_json(certificate)?;
    parsed.verify()?;
    Ok(format!(
        "{{\"valid\":true,\"method\":\"differentiate candidate and compare exactly\"}}"
    ))
}

fn sos_target(input: &str) -> Result<(crate::poly::Poly, crate::poly::VarTable), String> {
    let parsed = crate::parser::parse(input).map_err(|e| format!("命题解析失败：{}", e))?;
    if !parsed.claim.constraints.is_empty() {
        return Err("SOS 上传证书只接受无显式约束命题".into());
    }
    let sign = match parsed.claim.rel {
        crate::ast::Rel::Ge => 1,
        crate::ast::Rel::Le => -1,
        _ => return Err("SOS 只接受 >= 或 <= 命题".into()),
    };
    let lowered = crate::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs)
        .map_err(|e| format!("不能下降到普通多项式：{}", e))?;
    if !lowered.rules.is_empty() || !lowered.opaque_notes.is_empty()
        || !lowered.lhs.den.as_constant().map(|q| q == crate::rational::Rational::one()).unwrap_or(false)
        || !lowered.rhs.den.as_constant().map(|q| q == crate::rational::Rational::one()).unwrap_or(false)
    {
        return Err("SOS 只接受未经有理交叉相乘或不透明改写的多项式差".into());
    }
    let diff = lowered.lhs.num.sub(&lowered.rhs.num).map_err(|e| e.to_string())?;
    let target = if sign == 1 { diff } else { diff.scale(&crate::rational::Rational::from_i64(-1)) };
    Ok((target, lowered.vt))
}

fn sos_certificate_json(input: &str) -> Result<String, String> {
    let (target, vt) = sos_target(input)?;
    let cert = crate::sos::prove_nonneg(&target, &vt)?;
    Ok(format!(
        "{{\"status\":\"CERTIFIED\",\"certificate\":{},\"description\":{}}}",
        crate::sos::gram_certificate_to_json(&cert),
        crate::cert::jstr(&cert.description),
    ))
}

fn sos_check_json(input: &str, certificate: &str) -> Result<String, String> {
    let (target, vt) = sos_target(input)?;
    let cert = crate::sos::verify_gram_json(&target, &vt, certificate)?;
    Ok(format!(
        "{{\"valid\":true,\"basis_size\":{},\"description\":{}}}",
        cert.basis.len(), crate::cert::jstr(&cert.description),
    ))
}

const MAX_BODY: usize = 256 * 1024;
const MAX_HEADER: usize = 16 * 1024;

pub struct Config {
    pub port: u16,
    pub ledger_path: PathBuf,
    pub ui_path: PathBuf,
    pub opts: Options,
}

struct State {
    ledger: Mutex<Ledger>,
    cfg: Config,
}

pub fn serve(cfg: Config) -> Result<(), String> {
    let ledger = Ledger::open(&cfg.ledger_path)?;
    // 默认只绑定本机；设置 DMVK_BIND=0.0.0.0（或容器内运行时）才对外监听。
    let bind = std::env::var("DMVK_BIND").unwrap_or_else(|_| "127.0.0.1".to_string());
    let addr = format!("{}:{}", bind, cfg.port);
    let listener = TcpListener::bind(&addr)
        .map_err(|e| format!("无法监听 {}：{}", addr, e))?;
    println!("DMVK 本地服务已启动： http://{}", addr);
    println!("审计账本： {}", cfg.ledger_path.display());
    println!("Lean 4 ： {}", crate::lean::probe());
    println!("按 Ctrl+C 停止\n");

    let st = Arc::new(State { ledger: Mutex::new(ledger), cfg });

    for stream in listener.incoming() {
        match stream {
            Ok(s) => {
                let st2 = Arc::clone(&st);
                // 每个连接独立线程，互不阻塞
                std::thread::spawn(move || {
                    if let Err(e) = handle(s, &st2) {
                        eprintln!("连接处理失败：{}", e);
                    }
                });
            }
            Err(e) => eprintln!("接受连接失败：{}", e),
        }
    }
    Ok(())
}

fn handle(mut s: TcpStream, st: &State) -> Result<(), String> {
    let mut reader = BufReader::new(
        s.try_clone().map_err(|e| format!("{}", e))?,
    );

    // 读请求行与头部
    let mut req_line = String::new();
    reader
        .read_line(&mut req_line)
        .map_err(|e| format!("读取请求行失败：{}", e))?;
    if req_line.trim().is_empty() {
        return Ok(());
    }
    let parts: Vec<&str> = req_line.split_whitespace().collect();
    if parts.len() < 2 {
        return respond(&mut s, 400, "application/json", br#"{"error":"bad request"}"#);
    }
    let method = parts[0].to_string();
    let path = parts[1].to_string();

    let mut content_length = 0usize;
    let mut header_bytes = 0usize;
    loop {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("读取头部失败：{}", e))?;
        if n == 0 {
            break;
        }
        header_bytes += n;
        if header_bytes > MAX_HEADER {
            return respond(&mut s, 431, "application/json", br#"{"error":"header too large"}"#);
        }
        let t = line.trim();
        if t.is_empty() {
            break;
        }
        if let Some(v) = t.strip_prefix("Content-Length:") {
            content_length = v.trim().parse().unwrap_or(0);
        } else if let Some(v) = t.strip_prefix("content-length:") {
            content_length = v.trim().parse().unwrap_or(0);
        }
    }

    let mut body = vec![0u8; content_length.min(MAX_BODY)];
    if !body.is_empty() {
        reader
            .read_exact(&mut body)
            .map_err(|e| format!("读取请求体失败：{}", e))?;
    }

    match (method.as_str(), path.as_str()) {
        ("GET", "/") | ("GET", "/index.html") => {
            let ui = std::fs::read(&st.cfg.ui_path).unwrap_or_else(|_| {
                b"<h1>UI file missing</h1>".to_vec()
            });
            respond(&mut s, 200, "text/html; charset=utf-8", &ui)
        }
        ("GET", "/calculator") | ("GET", "/proof") => {
            // 合并入口：兼容路径会由 index.html 自动切换到对应标签。
            let ui = std::fs::read(&st.cfg.ui_path).unwrap_or_else(|_| {
                b"<h1>UI file missing</h1>".to_vec()
            });
            respond(&mut s, 200, "text/html; charset=utf-8", &ui)
        }
        ("GET", "/calculator.html") => {
            respond_ui_asset(&mut s, &st.cfg.ui_path, "calculator.html")
        }
        ("GET", "/proof_explorer.html") => {
            respond_ui_asset(&mut s, &st.cfg.ui_path, "proof_explorer.html")
        }
        ("GET", "/health") => {
            let lean = crate::lean::probe();
            let n = st.ledger.lock().unwrap().count();
            let j = format!(
                "{{\"status\":\"ok\",\"kernel\":\"DMVK 0.2.0\",\"lean\":\"{}\",\"records\":{}}}",
                crate::cert::json_escape(&lean),
                n
            );
            respond(&mut s, 200, "application/json", j.as_bytes())
        }
        ("GET", "/ledger") => {
            let lg = st.ledger.lock().unwrap();
            let recs = lg.records().unwrap_or_default();
            let chain_ok = match lg.verify_chain() {
                Ok(n) => format!("{{\"ok\":true,\"count\":{}}}", n),
                Err(e) => format!(
                    "{{\"ok\":false,\"error\":{}}}",
                    crate::cert::jstr(&e)
                ),
            };
            let items: Vec<String> = recs
                .iter()
                .rev()
                .take(200)
                .map(|r| r.to_json())
                .collect();
            let j = format!(
                "{{\"chain\":{},\"records\":[{}]}}",
                chain_ok,
                items.join(",")
            );
            respond(&mut s, 200, "application/json", j.as_bytes())
        }
        ("POST", "/integrate") => {
            let text = String::from_utf8_lossy(&body).to_string();
            let input = extract_json_string(&text, "input").ok_or_else(|| "missing input field".to_string());
            let variable = extract_json_string(&text, "variable").unwrap_or_else(|| "x".to_string());
            match input.and_then(|v| integration_json(&v, &variable)) {
                Ok(j) => respond(&mut s, 200, "application/json", j.as_bytes()),
                Err(e) => respond(&mut s, 400, "application/json", format!("{{\"error\":{}}}", crate::cert::jstr(&e)).as_bytes()),
            }
        }
        ("POST", "/integrate/check") => {
            let text = String::from_utf8_lossy(&body).to_string();
            let certificate = extract_json_value(&text, "certificate").ok_or_else(|| "missing certificate field".to_string());
            match certificate.and_then(|v| integration_check_json(&v)) {
                Ok(j) => respond(&mut s, 200, "application/json", j.as_bytes()),
                Err(e) => respond(&mut s, 400, "application/json", format!("{{\"error\":{}}}", crate::cert::jstr(&e)).as_bytes()),
            }
        }
        ("POST", "/sos") => {
            let text = String::from_utf8_lossy(&body).to_string();
            let input = extract_json_string(&text, "input").ok_or_else(|| "missing input field".to_string());
            match input.and_then(|v| sos_certificate_json(&v)) {
                Ok(j) => respond(&mut s, 200, "application/json", j.as_bytes()),
                Err(e) => respond(&mut s, 400, "application/json", format!("{{\"error\":{}}}", crate::cert::jstr(&e)).as_bytes()),
            }
        }
        ("POST", "/sos/check") => {
            let text = String::from_utf8_lossy(&body).to_string();
            let input = extract_json_string(&text, "input").ok_or_else(|| "missing input field".to_string());
            let certificate = extract_json_value(&text, "certificate").ok_or_else(|| "missing certificate field".to_string());
            match input.and_then(|v| certificate.and_then(|c| sos_check_json(&v, &c))) {
                Ok(j) => respond(&mut s, 200, "application/json", j.as_bytes()),
                Err(e) => respond(&mut s, 400, "application/json", format!("{{\"error\":{}}}", crate::cert::jstr(&e)).as_bytes()),
            }
        }
        ("POST", "/verify") => {
            let text = String::from_utf8_lossy(&body).to_string();
            let input = match extract_json_string(&text, "input") {
                Some(v) => v,
                None => {
                    return respond(
                        &mut s,
                        400,
                        "application/json",
                        br#"{"error":"missing input field"}"#,
                    )
                }
            };
            if input.len() > crate::parser::MAX_INPUT_BYTES {
                return respond(
                    &mut s,
                    400,
                    "application/json",
                    br#"{"error":"input too large"}"#,
                );
            }
            let rep = kernel::verify(&input, &st.cfg.opts);
            let fp = rep.cert.fingerprint();
            let mut lg = st.ledger.lock().unwrap();
            let ts = crate::now_iso();
            let rec = lg.append(&input, rep.verdict.name(), &fp, &ts);
            let rec_json = match rec {
                Ok(r) => r.to_json(),
                Err(e) => format!("{{\"error\":{}}}", crate::cert::jstr(&e)),
            };
            let j = format!(
                "{{\"verdict\":{},\"headline\":{},\"cert\":{},\"record\":{}}}",
                crate::cert::jstr(rep.verdict.name()),
                crate::cert::jstr(&rep.headline),
                rep.cert.to_json(),
                rec_json
            );
            respond(&mut s, 200, "application/json", j.as_bytes())
        }
        ("POST", "/trace") => {
            let text = String::from_utf8_lossy(&body).to_string();
            let input = match extract_json_string(&text, "input") {
                Some(v) => v,
                None => {
                    return respond(
                        &mut s,
                        400,
                        "application/json",
                        br#"{"error":"missing input field"}"#,
                    )
                }
            };
            if input.len() > crate::parser::MAX_INPUT_BYTES {
                return respond(
                    &mut s,
                    400,
                    "application/json",
                    br#"{"error":"input too large"}"#,
                );
            }
            match trace_for(&input, st.cfg.opts.use_lean) {
                Ok(j) => respond(&mut s, 200, "application/json", j.as_bytes()),
                Err(e) => {
                    let j = format!("{{\"ok\":false,\"error\":{}}}", crate::cert::jstr(&e));
                    respond(&mut s, 200, "application/json", j.as_bytes())
                }
            }
        }
        // MCP over HTTP（Streamable HTTP 的 JSON 响应形态）：
        // 同一 dispatch 与 stdio MCP 一致，单条或批量 JSON-RPC 均可。
        ("POST", "/mcp") => {
            let text = String::from_utf8_lossy(&body).to_string();
            if text.trim().is_empty() {
                return respond_cors(&mut s, 400, "application/json", br#"{"error":"empty request"}"#);
            }
            let trimmed = text.trim_start();
            let result = if trimmed.starts_with('[') {
                crate::mcp::handle_batch_text(&text)
            } else {
                crate::mcp::handle_message_text(&text).map(|opt| opt.unwrap_or_default())
            };
            match result {
                Ok(j) => respond_cors(&mut s, 200, "application/json", j.as_bytes()),
                Err(e) => {
                    let j = format!(
                        "{{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{{\"code\":-32700,\"message\":{}}}}}",
                        crate::cert::jstr(&e)
                    );
                    respond_cors(&mut s, 200, "application/json", j.as_bytes())
                }
            }
        }
        ("GET", "/mcp") | ("DELETE", "/mcp") => {
            respond_cors(&mut s, 200, "application/json", br#"{"ok":true,"transport":"POST JSON-RPC 2.0 (MCP)"}"#)
        }
        ("OPTIONS", _) => {
            let head = "HTTP/1.1 204 No Content\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type, Accept, Mcp-Session-Id, MCP-Protocol-Version\r\nAccess-Control-Max-Age: 600\r\nConnection: close\r\n\r\n";
            s.write_all(head.as_bytes()).and_then(|_| s.flush())
                .map_err(|e| format!("写响应失败：{}", e))
        }
        _ => respond(&mut s, 404, "application/json", br#"{"error":"not found"}"#),
    }
}

fn respond_ui_asset(s: &mut TcpStream, ui_path: &PathBuf, name: &str) -> Result<(), String> {
    let path = ui_path.with_file_name(name);
    match std::fs::read(path) {
        Ok(ui) => respond(s, 200, "text/html; charset=utf-8", &ui),
        Err(_) => respond(s, 404, "text/plain; charset=utf-8", b"UI asset not found"),
    }
}

fn respond(s: &mut TcpStream, code: u16, ctype: &str, body: &[u8]) -> Result<(), String> {
    let reason = match code {
        200 => "OK",
        400 => "Bad Request",
        404 => "Not Found",
        431 => "Request Header Fields Too Large",
        _ => "Error",
    };
    // 公开只读/计算 API：允许跨域调用（跨域访问只提交输入，不涉及凭据）。
    let head = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Headers: Content-Type, Accept, Mcp-Session-Id, MCP-Protocol-Version\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        code,
        reason,
        ctype,
        body.len()
    );
    s.write_all(head.as_bytes())
        .and_then(|_| s.write_all(body))
        .and_then(|_| s.flush())
        .map_err(|e| format!("写响应失败：{}", e))
}

/// 与 respond 相同但带 CORS 开放头（MCP 端点可被浏览器端客户端调用）。
fn respond_cors(s: &mut TcpStream, code: u16, ctype: &str, body: &[u8]) -> Result<(), String> {
    respond(s, code, ctype, body)
}

/// 从 JSON 体中提取字符串字段（只支持顶层字符串值）
fn extract_json_string(body: &str, key: &str) -> Option<String> {
    let pat = format!("\"{}\"", key);
    let i = body.find(&pat)? + pat.len();
    let rest = &body[i..];
    let rest = rest.trim_start();
    let rest = rest.strip_prefix(':')?.trim_start();
    let rest = rest.strip_prefix('"')?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next()? {
                'n' => out.push('\n'),
                't' => out.push('\t'),
                'r' => out.push('\r'),
                '"' => out.push('"'),
                '\\' => out.push('\\'),
                '/' => out.push('/'),
                'u' => {
                    let hex: String = chars.by_ref().take(4).collect();
                    let cp = u32::from_str_radix(&hex, 16).ok()?;
                    out.push(char::from_u32(cp)?);
                }
                _ => return None,
            },
            '"' => return Some(out),
            c => out.push(c),
        }
    }
    None
}

fn extract_json_value(body: &str, key: &str) -> Option<String> {
    let value = crate::json::parse(body).ok()?;
    match value.get(key)? {
        crate::json::Json::Str(s) => Some(s.clone()),
        other => Some(other.dump()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_string_extraction() {
        assert_eq!(
            extract_json_string(r#"{"input":"x = x"}"#, "input").unwrap(),
            "x = x"
        );
        assert_eq!(
            extract_json_string(r#"{"input":"a\"b"}"#, "input").unwrap(),
            "a\"b"
        );
        assert_eq!(
            extract_json_string(r#"{"input":"sin(x)^2+cos(x)^2 = 1"}"#, "input").unwrap(),
            "sin(x)^2+cos(x)^2 = 1"
        );
        assert!(extract_json_string(r#"{"other":"x"}"#, "input").is_none());
    }

    #[test]
    fn unicode_escape() {
        assert_eq!(
            extract_json_string(r#"{"input":"\u00e9"}"#, "input").unwrap(),
            "é"
        );
    }

    #[test]
    fn certified_integral_json_round_trips_and_rejects_tampering() {
        let result = crate::json::parse(&integration_json("1/(x^2+1)^2", "x").unwrap()).unwrap();
        assert_eq!(result.string("status").as_deref(), Some("CERTIFIED"));
        let certificate = result.get("certificate").unwrap().dump();
        assert!(integration_check_json(&certificate).unwrap().contains("true"));
        let mut parsed = crate::risch::IntegrationCertificate::from_json(&certificate).unwrap();
        parsed.antiderivative = crate::ast::Expr::num(0);
        assert!(integration_check_json(&parsed.to_json()).is_err());
    }

    #[test]
    fn sos_json_api_round_trips_external_gram_certificate() {
        let response = crate::json::parse(&sos_certificate_json("x^2+2*x*y+y^2 >= 0").unwrap()).unwrap();
        assert_eq!(response.string("status").as_deref(), Some("CERTIFIED"));
        let certificate = response.get("certificate").unwrap().dump();
        assert!(sos_check_json("x^2+2*x*y+y^2 >= 0", &certificate).unwrap().contains("true"));
        assert!(sos_check_json("x^2+2*x*y+y^2 >= 0", r#"{"basis":[[0,0],[1,0]],"gram":[["1","0"],["0","1"]]}"#).is_err());
    }

    #[test]
    fn derivative_trace_api_recomputes_without_proposition_verdict() {
        let response = crate::json::parse(&trace_for("d/dx x^3 + 2*x*y", false).unwrap()).unwrap();
        assert_eq!(response.get("math_replay_ok"), Some(&crate::json::Json::Bool(true)));
        let trace = response.get("trace").unwrap();
        assert_eq!(trace.string("verdict").as_deref(), Some(""));
        let steps = trace.get("steps").unwrap().as_array().unwrap();
        assert_eq!(steps[1].string("output_ast").as_deref(), Some("3*x^2 + 2*y"));
        assert!(trace_for("d/dx 1/x", false).is_err());
        assert!(trace_for("d/de e^2", false).is_err());
    }

    #[test]
    fn rational_trace_api_rejects_discarding_denominators() {
        assert!(trace_for("1/x = 1/y", false).is_err());
    }
}
