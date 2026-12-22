//! 数学证书与只追加审计链。
//!
//! 设计要点：
//!   1. 每个结论都必须附带**可独立复核**的证书对象。
//!   2. 证据链是只追加的：每条记录包含前一条的哈希，形成哈希链；
//!      任何篡改或删行都会使链断裂。
//!   3. 证书内容是**重建判定所需的全部数据**，复核方无需信任生成方的内存状态。

use crate::sha256;
use std::fmt::Write as _;
use std::io::{Read, Seek, SeekFrom, Write as IoWrite};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

/// UTC 时间戳（ISO 8601）。零依赖实现。
pub fn now_iso() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let days = (secs / 86400) as i64;
    let rem = secs % 86400;
    let (y, m, d) = civil_from_days(days);
    format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}Z",
        y, m, d, rem / 3600, (rem % 3600) / 60, rem % 60
    )
}

/// Howard Hinnant 的 civil_from_days 算法
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719468;
    let era = if z >= 0 { z } else { z - 146096 } / 146097;
    let doe = (z - era * 146097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    (if m <= 2 { y + 1 } else { y }, m, d)
}

// ------------------------------------------------------------------ JSON

pub fn json_escape(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 8);
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o
}

pub fn jstr(s: &str) -> String {
    format!("\"{}\"", json_escape(s))
}

pub fn jarr(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|s| jstr(s)).collect::<Vec<_>>().join(","))
}

// ------------------------------------------------------------------ 证书

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertKind {
    /// 代数恒等：差在多项式环中约化为零
    AlgebraicIdentity,
    /// 反例：给定赋值使关系不成立
    Counterexample,
    /// 数值证书：严格区间包络
    NumericBound,
    /// 精确平方和分解：展开后逐项等于目标多项式
    SumOfSquares,
    /// 条件成立：仅在补充定义域条件下成立
    DomainConditional,
    /// Lean 4 内核检查通过
    LeanProof,
    /// 无法判定
    Inconclusive,
}

impl CertKind {
    pub fn name(&self) -> &'static str {
        match self {
            CertKind::AlgebraicIdentity => "AlgebraicIdentity",
            CertKind::Counterexample => "Counterexample",
            CertKind::NumericBound => "NumericBound",
            CertKind::SumOfSquares => "SumOfSquares",
            CertKind::DomainConditional => "DomainConditional",
            CertKind::LeanProof => "LeanProof",
            CertKind::Inconclusive => "Inconclusive",
        }
    }
}

/// 一条代数重写规则的证书形式
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleCert {
    pub var: String,
    pub power: u32,
    pub replacement: String,
}

/// 反例证书
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    /// 变量赋值
    pub assignment: Vec<(String, String)>,
    /// 左式在該点的严格区间
    pub lhs_interval: (String, String),
    pub rhs_interval: (String, String),
    /// 差值区间（严格不含 0）
    pub diff_interval: (String, String),
}

impl Counterexample {
    pub fn to_json(&self) -> String {
        let asg: Vec<String> = self
            .assignment
            .iter()
            .map(|(k, v)| format!("{}:{}", jstr(k), jstr(v)))
            .collect();
        format!(
            "{{\"assignment\":{{{}}},\"lhs\":[{},{}],\"rhs\":[{},{}],\"diff\":[{},{}]}}",
            asg.join(","),
            jstr(&self.lhs_interval.0),
            jstr(&self.lhs_interval.1),
            jstr(&self.rhs_interval.0),
            jstr(&self.rhs_interval.1),
            jstr(&self.diff_interval.0),
            jstr(&self.diff_interval.1)
        )
    }
}

/// 完整证书
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cert {
    pub kind: CertKind,
    /// 原始输入
    pub input: String,
    /// 命题的规范形式
    pub claim: String,
    /// 变量表（按 VarId 顺序）
    pub vars: Vec<String>,
    /// 使用的代数重写规则
    pub rules: Vec<RuleCert>,
    /// 判定步骤链（人类可读 + 可重建）
    pub steps: Vec<String>,
    /// 定义域条件
    pub domain: Vec<String>,
    /// 反例（若有）
    pub counterexample: Option<Counterexample>,
    /// 数值区间（若有）
    pub interval: Option<(String, String)>,
    /// Lean 源码（若有）
    pub lean_source: Option<String>,
    /// Lean 内核输出摘要（若有）
    pub lean_output: Option<String>,
    pub conclusion: String,
}

impl Cert {
    pub fn to_json(&self) -> String {
        let rules: Vec<String> = self
            .rules
            .iter()
            .map(|r| {
                format!(
                    "{{\"var\":{},\"power\":{},\"replacement\":{}}}",
                    jstr(&r.var),
                    r.power,
                    jstr(&r.replacement)
                )
            })
            .collect();
        let ce = match &self.counterexample {
            Some(c) => c.to_json(),
            None => "null".to_string(),
        };
        let iv = match &self.interval {
            Some((a, b)) => format!("[{},{}]", jstr(a), jstr(b)),
            None => "null".to_string(),
        };
        let lean_src = match &self.lean_source {
            Some(s) => jstr(s),
            None => "null".to_string(),
        };
        let lean_out = match &self.lean_output {
            Some(s) => jstr(s),
            None => "null".to_string(),
        };
        format!(
            concat!(
                "{{\"kind\":{},\"input\":{},\"claim\":{},\"vars\":{},\"rules\":[{}],",
                "\"steps\":{},\"domain\":{},\"counterexample\":{},\"interval\":{},",
                "\"lean_source\":{},\"lean_output\":{},\"conclusion\":{}}}"
            ),
            jstr(self.kind.name()),
            jstr(&self.input),
            jstr(&self.claim),
            jarr(&self.vars),
            rules.join(","),
            jarr(&self.steps),
            jarr(&self.domain),
            ce,
            iv,
            lean_src,
            lean_out,
            jstr(&self.conclusion)
        )
    }

    /// 生成可直接粘入论文附录的 LaTeX 证书。
    ///
    /// 使用 LaTeX 原生转义，不依赖任何宏包。
    pub fn to_latex(&self) -> String {
        fn esc(s: &str) -> String {
            s.replace('\\', "\\textbackslash{}")
                .replace('{', "\\{")
                .replace('}', "\\}")
                .replace('$', "\\$")
                .replace('&', "\\&")
                .replace('#', "\\#")
                .replace('%', "\\%")
                .replace('_', "\\_")
                .replace('^', "\\textasciicircum{}")
                .replace('<', "\\textless{}")
                .replace('>', "\\textgreater{}")
        }
        let mut out = String::new();
        out.push_str("% ---- DMVK certificate (generated) ----\n");
        out.push_str("\\begin{description}\n");
        out.push_str(&format!("  \\item[Verdict] \\texttt{{{}}}\n", esc(self.kind.name())));
        out.push_str(&format!("  \\item[Claim] ${}$\n", esc(&self.claim)));
        out.push_str(&format!("  \\item[Conclusion] {}\n", esc(&self.conclusion)));
        if !self.domain.is_empty() {
            out.push_str("  \\item[Domain]\\begin{itemize}\n");
            for d in &self.domain {
                out.push_str(&format!("    \\item $\\{}$\n", esc(d)));
            }
            out.push_str("  \\end{itemize}\n");
        }
        if let Some(ce) = &self.counterexample {
            out.push_str("  \\item[Counterexample]\\begin{itemize}\n");
            for (k, v) in &ce.assignment {
                out.push_str(&format!("    \\item ${} = {}$\n", esc(k), esc(v)));
            }
            out.push_str(&format!("    \\item Difference interval: $[{}, {}]$ (strictly nonzero)\n",
                esc(&ce.diff_interval.0), esc(&ce.diff_interval.1)));
            out.push_str("  \\end{itemize}\n");
        }
        out.push_str("  \\item[Verification steps]\\begin{enumerate}\n");
        for st in &self.steps {
            out.push_str(&format!("    \\item \\texttt{{{}}}\n", esc(st)));
        }
        out.push_str("  \\end{enumerate}\n");
        out.push_str(&format!("  \\item[Certificate SHA-256] \\texttt{{{}}}\n", self.fingerprint()));
        out.push_str("\\end{description}\n");
        out
    }

    /// 证书的指纹：对其规范 JSON 取 SHA-256
    pub fn fingerprint(&self) -> String {
        sha256::hexdigest(self.to_json().as_bytes())
    }
}

// ------------------------------------------------------------------ 审计链

/// 一条审计记录
#[derive(Clone, Debug)]
pub struct Record {
    pub seq: u64,
    pub timestamp: String,
    pub input: String,
    pub verdict: String,
    pub cert_fingerprint: String,
    pub prev_hash: String,
    pub hash: String,
}

impl Record {
    /// 参与哈希的载荷（不含 hash 自身）
    pub fn payload(&self) -> String {
        format!(
            "{}|{}|{}|{}|{}|{}",
            self.seq, self.timestamp, self.input, self.verdict, self.cert_fingerprint,
            self.prev_hash
        )
    }
    pub fn to_json(&self) -> String {
        format!(
            concat!(
                "{{\"seq\":{},\"timestamp\":{},\"input\":{},\"verdict\":{},",
                "\"cert_fingerprint\":{},\"prev_hash\":{},\"hash\":{}}}"
            ),
            self.seq,
            jstr(&self.timestamp),
            jstr(&self.input),
            jstr(&self.verdict),
            jstr(&self.cert_fingerprint),
            jstr(&self.prev_hash),
            jstr(&self.hash)
        )
    }
}

/// 只追加审计账本。写入后不修改、不删除。
pub struct Ledger {
    path: std::path::PathBuf,
    last_hash: String,
    seq: u64,
}

impl Ledger {
    /// 打开账本；不存在则创建。加载时会校验整条哈希链。
    pub fn open(path: &std::path::Path) -> Result<Ledger, String> {
        let mut seq = 0u64;
        let mut last = "0".repeat(64);
        if path.exists() {
            let data = std::fs::read_to_string(path)
                .map_err(|e| format!("读取账本失败：{}", e))?;
            for (ln, line) in data.lines().enumerate() {
                if line.trim().is_empty() {
                    continue;
                }
                let rec = parse_record(line)
                    .ok_or_else(|| format!("账本第 {} 行格式损坏", ln + 1))?;
                if rec.prev_hash != last {
                    return Err(format!(
                        "账本第 {} 行哈希链断裂：prev_hash 与上一条不符",
                        ln + 1
                    ));
                }
                let expect = sha256::hexdigest(rec.payload().as_bytes());
                if rec.hash != expect {
                    return Err(format!("账本第 {} 行哈希不匹配，内容被篡改", ln + 1));
                }
                if rec.seq != seq {
                    return Err(format!("账本第 {} 行序号不连续", ln + 1));
                }
                seq += 1;
                last = rec.hash.clone();
            }
        }
        Ok(Ledger { path: path.to_path_buf(), last_hash: last, seq })
    }

    pub fn head(&self) -> &str {
        &self.last_hash
    }
    pub fn count(&self) -> u64 {
        self.seq
    }

    /// 追加一条记录。只追加，从不改写既有行。
    ///
    /// 跨进程安全：整个"读取链头 → 构造记录 → 追加 → 落盘"过程持有
    /// 文件独占锁，并从磁盘重新读取最新链头（而非使用打开时的缓存），
    /// 避免两个进程同时追加导致哈希链断裂。
    pub fn append(
        &mut self,
        input: &str,
        verdict: &str,
        cert_fp: &str,
        timestamp: &str,
    ) -> Result<Record, String> {
        let mut f = std::fs::OpenOptions::new()
            .create(true)
            .read(true)
            .append(true)
            .open(&self.path)
            .map_err(|e| format!("打开账本失败：{}", e))?;
        // 跨进程互斥：防止两个进程同时追加导致哈希链断裂。
        let _guard = FileLock::acquire(&self.path, 10_000)?;

        // 持锁期间从磁盘重新读取真实链头
        let mut content = String::new();
        f.seek(SeekFrom::Start(0))
            .map_err(|e| format!("读取账本失败：{}", e))?;
        f.read_to_string(&mut content)
            .map_err(|e| format!("读取账本失败：{}", e))?;
        let (mut seq, mut last) = (0u64, "0".repeat(64));
        for line in content.lines() {
            if line.trim().is_empty() {
                continue;
            }
            let r = parse_record(line)
                .ok_or_else(|| "账本存在无法解析的行，拒绝追加".to_string())?;
            if r.prev_hash != last {
                return Err("账本哈希链已断裂，拒绝追加".to_string());
            }
            if sha256::hexdigest(r.payload().as_bytes()) != r.hash {
                return Err("账本存在被篡改的行，拒绝追加".to_string());
            }
            last = r.hash;
            seq += 1;
        }

        let mut rec = Record {
            seq,
            timestamp: timestamp.to_string(),
            input: input.to_string(),
            verdict: verdict.to_string(),
            cert_fingerprint: cert_fp.to_string(),
            prev_hash: last,
            hash: String::new(),
        };
        rec.hash = sha256::hexdigest(rec.payload().as_bytes());

        f.seek(SeekFrom::End(0))
            .map_err(|e| format!("定位账本末尾失败：{}", e))?;
        writeln!(f, "{}", rec.to_json())
            .and_then(|_| f.flush())
            .map_err(|e| format!("写入账本失败：{}", e))?;
        f.sync_all().map_err(|e| format!("落盘失败：{}", e))?;
        // 锁由 _guard 的 Drop 自动释放（删除锁文件）。

        self.seq = seq + 1;
        self.last_hash = rec.hash.clone();
        Ok(rec)
    }

    /// 全链校验
    pub fn verify_chain(&self) -> Result<usize, String> {
        let data = std::fs::read_to_string(&self.path)
            .map_err(|e| format!("读取账本失败：{}", e))?;
        let mut seq = 0u64;
        let mut last = "0".repeat(64);
        let mut n = 0usize;
        for (ln, line) in data.lines().enumerate() {
            if line.trim().is_empty() {
                continue;
            }
            let rec = parse_record(line)
                .ok_or_else(|| format!("第 {} 行格式损坏", ln + 1))?;
            if rec.prev_hash != last {
                return Err(format!("第 {} 行哈希链断裂", ln + 1));
            }
            let expect = sha256::hexdigest(rec.payload().as_bytes());
            if rec.hash != expect {
                return Err(format!("第 {} 行内容被篡改", ln + 1));
            }
            if rec.seq != seq {
                return Err(format!("第 {} 行序号不连续", ln + 1));
            }
            seq += 1;
            last = rec.hash;
            n += 1;
        }
        Ok(n)
    }

    /// 读取全部记录
    pub fn records(&self) -> Result<Vec<Record>, String> {
        let data = std::fs::read_to_string(&self.path)
            .map_err(|e| format!("读取账本失败：{}", e))?;
        let mut out = Vec::new();
        for line in data.lines() {
            if line.trim().is_empty() {
                continue;
            }
            if let Some(r) = parse_record(line) {
                out.push(r);
            }
        }
        Ok(out)
    }
}

/// 极简 JSON 字段提取（账本行结构固定，无需完整解析器）
fn json_field(line: &str, key: &str) -> Option<String> {
    let pat = format!("\"{}\":", key);
    let i = line.find(&pat)? + pat.len();
    let rest = &line[i..];
    if let Some(stripped) = rest.strip_prefix('"') {
        let mut out = String::new();
        let mut esc = false;
        for c in stripped.chars() {
            if esc {
                match c {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'u' => {
                        // 简化：仅处理 < 0x20 的转义，直接跳过
                        break;
                    }
                    other => out.push(other),
                }
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                return Some(out);
            } else {
                out.push(c);
            }
        }
        None
    } else {
        let end = rest.find([',', '}'])?;
        Some(rest[..end].trim().to_string())
    }
}

fn parse_record(line: &str) -> Option<Record> {
    Some(Record {
        seq: json_field(line, "seq")?.parse().ok()?,
        timestamp: json_field(line, "timestamp")?,
        input: json_field(line, "input")?,
        verdict: json_field(line, "verdict")?,
        cert_fingerprint: json_field(line, "cert_fingerprint")?,
        prev_hash: json_field(line, "prev_hash")?,
        hash: json_field(line, "hash")?,
    })
}

/// 跨进程互斥锁（零依赖实现）。
///
/// 不用 `std::fs::File::lock`（该 API 需要 Rust 1.89+），改为经典的
/// "原子创建锁文件"互斥：`create_new` 在同一文件系统上是原子操作，
/// 因此两个进程只有一个能创建成功。锁文件内写入持有者 PID 与时间戳，
/// 用于识别陈旧锁（进程崩溃后残留）。
///
/// 账本场景下这是必需的：两个进程同时追加会破坏哈希链。
pub struct FileLock {
    path: PathBuf,
    held: bool,
}

impl FileLock {
    /// 尝试获取账本锁，最长等待 `wait_ms` 毫秒。
    pub fn acquire(path: &Path, wait_ms: u64) -> Result<FileLock, String> {
        let lock_path = PathBuf::from(format!("{}.lock", path.display()));
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(wait_ms);
        loop {
            match std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(mut f) => {
                    let _ = writeln!(f, "{} {}", std::process::id(), now_iso());
                    let _ = f.flush();
                    return Ok(FileLock { path: lock_path, held: true });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    // 已有锁：判断是否为陈旧锁（持有进程已不存在）
                    if is_stale_lock(&lock_path) {
                        let _ = std::fs::remove_file(&lock_path);
                        continue;
                    }
                    if std::time::Instant::now() >= deadline {
                        return Err(format!(
                            "获取账本锁超时（{} 已被其他进程持有）",
                            lock_path.display()
                        ));
                    }
                    std::thread::sleep(std::time::Duration::from_millis(20));
                }
                Err(e) => {
                    return Err(format!("获取账本锁失败：{}", e));
                }
            }
        }
    }
}

impl Drop for FileLock {
    fn drop(&mut self) {
        if self.held {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

/// 锁文件里的 PID 是否已经不存在（陈旧锁判定）。
fn is_stale_lock(lock_path: &Path) -> bool {
    let content = match std::fs::read_to_string(lock_path) {
        Ok(c) => c,
        Err(_) => return false,
    };
    let pid: u32 = match content.split_whitespace().next().and_then(|s| s.parse().ok()) {
        Some(p) => p,
        None => return false,
    };
    if pid == std::process::id() {
        return false;
    }
    // Unix 下 /proc 可判定进程存活；Windows 下退化为"锁文件过旧即视为陈旧"。
    #[cfg(unix)]
    {
        return !Path::new(&format!("/proc/{}", pid)).exists();
    }
    #[cfg(not(unix))]
    {
        match std::fs::metadata(lock_path).and_then(|m| m.modified()) {
            Ok(t) => t.elapsed().map(|d| d.as_secs() > 300).unwrap_or(false),
            Err(_) => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp(name: &str) -> std::path::PathBuf {
        let mut p = std::env::temp_dir();
        p.push(format!("dmvk_test_{}_{}", name, std::process::id()));
        let _ = std::fs::remove_file(&p);
        p
    }

    #[test]
    fn json_escape_basic() {
        assert_eq!(json_escape("a\"b"), "a\\\"b");
        assert_eq!(json_escape("a\nb"), "a\\nb");
    }

    #[test]
    fn ledger_append_and_verify() {
        let p = tmp("chain");
        {
            let mut l = Ledger::open(&p).unwrap();
            l.append("x = x", "EXACT", "fp1", "2026-12-21T00:00:00Z").unwrap();
            l.append("x = y", "REFUTED", "fp2", "2026-12-21T00:00:01Z").unwrap();
            assert_eq!(l.count(), 2);
        }
        let l = Ledger::open(&p).unwrap();
        assert_eq!(l.count(), 2);
        assert_eq!(l.verify_chain().unwrap(), 2);
        let recs = l.records().unwrap();
        assert_eq!(recs[0].verdict, "EXACT");
        assert_eq!(recs[1].prev_hash, recs[0].hash);
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn ledger_detects_tampering() {
        let p = tmp("tamper");
        {
            let mut l = Ledger::open(&p).unwrap();
            l.append("x = x", "EXACT", "fp1", "t1").unwrap();
            l.append("x = y", "REFUTED", "fp2", "t2").unwrap();
        }
        // 篡改第一行的判定结果
        let data = std::fs::read_to_string(&p).unwrap();
        let bad = data.replacen("EXACT", "PROVEN", 1);
        std::fs::write(&p, bad).unwrap();
        assert!(Ledger::open(&p).is_err());
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn ledger_detects_deletion() {
        let p = tmp("delete");
        {
            let mut l = Ledger::open(&p).unwrap();
            l.append("a = a", "EXACT", "f1", "t1").unwrap();
            l.append("b = b", "EXACT", "f2", "t2").unwrap();
            l.append("c = c", "EXACT", "f3", "t3").unwrap();
        }
        let data = std::fs::read_to_string(&p).unwrap();
        let lines: Vec<&str> = data.lines().collect();
        // 删掉中间一行
        std::fs::write(&p, format!("{}\n{}\n", lines[0], lines[2])).unwrap();
        assert!(Ledger::open(&p).is_err());
        let _ = std::fs::remove_file(&p);
    }

    #[test]
    fn cert_fingerprint_stable() {
        let c = Cert {
            kind: CertKind::AlgebraicIdentity,
            input: "sin(x)^2+cos(x)^2 = 1".into(),
            claim: "sin(x)^2 + cos(x)^2 = 1".into(),
            vars: vec!["sin(x)".into(), "cos(x)".into()],
            rules: vec![],
            steps: vec!["cross-multiply".into()],
            domain: vec![],
            counterexample: None,
            interval: None,
            lean_source: None,
            lean_output: None,
            conclusion: "difference reduces to 0".into(),
        };
        assert_eq!(c.fingerprint(), c.fingerprint());
        assert_eq!(c.fingerprint().len(), 64);
    }
}
