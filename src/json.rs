//! 零依赖 JSON 解析与序列化（MCP 传输层专用）。
//!
//! 数字保留原始字符串形式，避免解析-再序列化造成的精度损失。

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(m) => m.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }
    pub fn as_array(&self) -> Option<&Vec<Json>> {
        match self {
            Json::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn string(&self, key: &str) -> Option<String> {
        self.get(key).and_then(|v| v.as_str()).map(|s| s.to_string())
    }
    pub fn bool_or(&self, key: &str, default: bool) -> bool {
        self.get(key).and_then(|v| v.as_bool()).unwrap_or(default)
    }

    /// 紧凑序列化
    pub fn dump(&self) -> String {
        match self {
            Json::Null => "null".to_string(),
            Json::Bool(b) => b.to_string(),
            Json::Num(n) => n.clone(),
            Json::Str(s) => quote(s),
            Json::Arr(a) => format!("[{}]", a.iter().map(|x| x.dump()).collect::<Vec<_>>().join(",")),
            Json::Obj(o) => format!(
                "{{{}}}",
                o.iter()
                    .map(|(k, v)| format!("{}:{}", quote(k), v.dump()))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        }
    }
}

pub fn quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn obj(pairs: Vec<(&str, Json)>) -> Json {
    Json::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}
pub fn s(v: &str) -> Json {
    Json::Str(v.to_string())
}
pub fn b(v: bool) -> Json {
    Json::Bool(v)
}

// ------------------------------------------------------------------ 解析器

struct P<'a> {
    b: &'a [u8],
    i: usize,
}

impl<'a> P<'a> {
    fn skip_ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }
    fn eat(&mut self, c: u8) -> bool {
        self.skip_ws();
        if self.peek() == Some(c) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn value(&mut self) -> Result<Json, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.object(),
            Some(b'[') => self.array(),
            Some(b'"') => Ok(Json::Str(self.string()?)),
            Some(b't') => {
                self.literal(b"true")?;
                Ok(Json::Bool(true))
            }
            Some(b'f') => {
                self.literal(b"false")?;
                Ok(Json::Bool(false))
            }
            Some(b'n') => {
                self.literal(b"null")?;
                Ok(Json::Null)
            }
            Some(c) if c == b'-' || c.is_ascii_digit() => self.number(),
            Some(c) => Err(format!("意外字符 '{}' @ {}", c as char, self.i)),
            None => Err("JSON 意外结束".to_string()),
        }
    }
    fn literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.b.get(self.i..self.i + lit.len()) == Some(lit) {
            self.i += lit.len();
            Ok(())
        } else {
            Err(format!("字面量不匹配 @ {}", self.i))
        }
    }
    fn string(&mut self) -> Result<String, String> {
        self.skip_ws();
        if self.peek() != Some(b'"') {
            return Err(format!("期望字符串 @ {}", self.i));
        }
        self.i += 1;
        let mut out = String::new();
        while self.i < self.b.len() {
            let c = self.b[self.i];
            self.i += 1;
            match c {
                b'"' => return Ok(out),
                b'\\' => {
                    let e = self.peek().ok_or("转义后意外结束")?;
                    self.i += 1;
                    match e {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'b' => out.push('\u{08}'),
                        b'f' => out.push('\u{0c}'),
                        b'u' => {
                            if self.i + 4 > self.b.len() {
                                return Err("\\u 转义不完整".into());
                            }
                            let hex = std::str::from_utf8(&self.b[self.i..self.i + 4])
                                .map_err(|_| "非法 unicode 转义".to_string())?;
                            let cp = u32::from_str_radix(hex, 16)
                                .map_err(|_| "非法 unicode 转义".to_string())?;
                            self.i += 4;
                            // 处理代理对
                            let ch = if (0xD800..=0xDBFF).contains(&cp) {
                                if self.b.get(self.i..self.i + 2) == Some(&[b'\\', b'u'][..])
                                    && self.i + 6 <= self.b.len()
                                {
                                    let h2 = std::str::from_utf8(&self.b[self.i + 2..self.i + 6])
                                        .map_err(|_| "非法代理对".to_string())?;
                                    let cp2 = u32::from_str_radix(h2, 16)
                                        .map_err(|_| "非法代理对".to_string())?;
                                    self.i += 6;
                                    let full = 0x10000 + ((cp - 0xD800) << 10) + (cp2 - 0xDC00);
                                    char::from_u32(full).ok_or("非法码点")?
                                } else {
                                    return Err("孤立代理项".into());
                                }
                            } else {
                                char::from_u32(cp).ok_or("非法码点")?
                            };
                            out.push(ch);
                        }
                        _ => return Err(format!("非法转义 \\{}", e as char)),
                    }
                }
                c if c < 0x20 => return Err("字符串中含控制字符".into()),
                _ => {
                    // 从 UTF-8 字节流取一个完整字符
                    let start = self.i - 1;
                    let len = utf8_len(c);
                    if start + len > self.b.len() {
                        return Err("截断的 UTF-8 字符".into());
                    }
                    let ch = std::str::from_utf8(&self.b[start..start + len])
                        .map_err(|_| "非法 UTF-8".to_string())?;
                    out.push_str(ch);
                    self.i = start + len;
                }
            }
        }
        Err("字符串未闭合".into())
    }
    fn number(&mut self) -> Result<Json, String> {
        self.skip_ws();
        let start = self.i;
        if self.peek() == Some(b'-') {
            self.i += 1;
        }
        while let Some(c) = self.peek() {
            if c.is_ascii_digit() || matches!(c, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.i += 1;
            } else {
                break;
            }
        }
        if self.i == start {
            return Err("非法数字".into());
        }
        let raw = std::str::from_utf8(&self.b[start..self.i])
            .map_err(|_| "非法数字".to_string())?;
        // 校验
        raw.parse::<f64>().map_err(|_| format!("非法数字 {}", raw))?;
        Ok(Json::Num(raw.to_string()))
    }
    fn array(&mut self) -> Result<Json, String> {
        self.eat(b'[');
        let mut a = Vec::new();
        self.skip_ws();
        if self.eat(b']') {
            return Ok(Json::Arr(a));
        }
        loop {
            a.push(self.value()?);
            if self.eat(b']') {
                return Ok(Json::Arr(a));
            }
            if !self.eat(b',') {
                return Err(format!("数组缺少逗号 @ {}", self.i));
            }
        }
    }
    fn object(&mut self) -> Result<Json, String> {
        self.eat(b'{');
        let mut o = Vec::new();
        self.skip_ws();
        if self.eat(b'}') {
            return Ok(Json::Obj(o));
        }
        loop {
            self.skip_ws();
            let k = self.string()?;
            if !self.eat(b':') {
                return Err(format!("对象缺少冒号 @ {}", self.i));
            }
            let v = self.value()?;
            o.push((k, v));
            if self.eat(b'}') {
                return Ok(Json::Obj(o));
            }
            if !self.eat(b',') {
                return Err(format!("对象缺少逗号 @ {}", self.i));
            }
        }
    }
}

fn utf8_len(first: u8) -> usize {
    if first < 0x80 {
        1
    } else if first & 0xE0 == 0xC0 {
        2
    } else if first & 0xF0 == 0xE0 {
        3
    } else if first & 0xF8 == 0xF0 {
        4
    } else {
        1
    }
}

pub fn parse(s: &str) -> Result<Json, String> {
    let mut p = P { b: s.as_bytes(), i: 0 };
    let v = p.value()?;
    p.skip_ws();
    if p.i != p.b.len() {
        return Err(format!("JSON 末尾有多余内容 @ {}", p.i));
    }
    Ok(v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_basic() {
        let v = parse(r#"{"a":1,"b":"x","c":[true,null],"d":-2.5e3}"#).unwrap();
        assert_eq!(v.string("b").unwrap(), "x");
        assert_eq!(v.get("a"), Some(&Json::Num("1".to_string())));
        assert_eq!(v.get("d"), Some(&Json::Num("-2.5e3".to_string())));
        assert_eq!(v.get("c").unwrap().as_array().unwrap().len(), 2);
    }

    #[test]
    fn parse_escapes() {
        let v = parse(r#"{"s":"a\"b\n\\c\u00e9"}"#).unwrap();
        assert_eq!(v.string("s").unwrap(), "a\"b\n\\cé");
    }

    #[test]
    fn parse_surrogate_pair() {
        let v = parse(r#"{"s":"\ud83d\ude0b"}"#).unwrap();
        assert_eq!(v.string("s").unwrap(), "😋");
    }

    #[test]
    fn roundtrip() {
        let src = r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"dmvk_verify","arguments":{"input":"x = x"}}}"#;
        let v = parse(src).unwrap();
        let out = v.dump();
        assert_eq!(parse(&out).unwrap(), v);
    }

    #[test]
    fn rejects_malformed() {
        assert!(parse(r#"{"a":}"#).is_err());
        assert!(parse(r#"[1,2"#).is_err());
        assert!(parse(r#"{"a":1} junk"#).is_err());
        assert!(parse(r#""unterminated"#).is_err());
    }
}
