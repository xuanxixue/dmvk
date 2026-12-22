//! 零依赖本地 HTTP 服务。
//!
//! 只监听 127.0.0.1，只提供三个端点：
//!   GET  /          —— 本地界面
//!   POST /verify    —— 提交命题，返回 Verdict + 证书 + 审计记录
//!   GET  /ledger    —— 审计链（含完整性校验结果）
//!   GET  /health    —— 运行状态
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
    let parsed = crate::parser::parse(input).map_err(|e| format!("解析失败：{}", e))?;
    let lowered = crate::normalize::lower_claim(&parsed.claim.lhs, &parsed.claim.rhs)
        .map_err(|e| format!("无法生成代数轨迹（表达式不可代数化）：{}", e))?;
    let trace = crate::algebra_trace::trace_polynomial_identity(
        input,
        &crate::normalize::canon(&parsed.claim.lhs),
        &crate::normalize::canon(&parsed.claim.rhs),
        &lowered.lhs.num,
        &lowered.rhs.num,
        &lowered.vt,
    );
    let rep = kernel::verify(input, &Options { use_lean, max_points: 4000 });
    let mut trace = trace;
    trace.verdict = rep.verdict.name().to_string();
    let (ok, _report) = trace.replay_verify();
    Ok(format!(
        "{{\"ok\":{},\"trace\":{}}}",
        ok,
        trace.to_json()
    ))
}

const MAX_BODY: usize = 64 * 1024;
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
    let addr = format!("127.0.0.1:{}", cfg.port);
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
        ("GET", "/calculator") | ("GET", "/calculator.html")
        | ("GET", "/proof") | ("GET", "/proof_explorer.html") => {
            // 统一入口：所有子功能已合并进 index.html，旧路径重定向回首页
            let ui = std::fs::read(&st.cfg.ui_path).unwrap_or_else(|_| {
                b"<h1>UI file missing</h1>".to_vec()
            });
            respond(&mut s, 200, "text/html; charset=utf-8", &ui)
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
        _ => respond(&mut s, 404, "application/json", br#"{"error":"not found"}"#),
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
    let head = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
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
}
