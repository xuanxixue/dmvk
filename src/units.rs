//! 量纲检查（物理一致性）。
//!
//! 这是 DMVK 与普通符号计算器最关键的差别之一：
//! `E = m*v` 在纯数学上可以是合法恒等式，DMVK 的代数层会判 EXACT，
//! 但它的量纲是错的。本模块独立检查量纲，把这类错误拦下来。
//!
//! 七个 SI 基本量纲：M 质量、L 长度、T 时间、I 电流、Θ 温度、N 物质的量、J 光强。

use crate::ast::Expr;
use std::collections::BTreeMap;

pub const BASES: [&str; 7] = ["M", "L", "T", "I", "Th", "N", "J"];

pub type Dim = [i32; 7];

#[derive(Clone, Debug, Default)]
pub struct DimEnv {
    pub vars: BTreeMap<String, Dim>,
    /// 未声明符号是否默认无量纲
    pub strict: bool,
}

impl DimEnv {
    pub fn new() -> DimEnv {
        DimEnv { vars: BTreeMap::new(), strict: false }
    }
    pub fn declare(&mut self, name: &str, dim: Dim) {
        self.vars.insert(name.to_string(), dim);
    }
}

/// 解析量纲字符串：`L/T`、`M*L^2*T^-2`、`1`（无量纲）
pub fn parse_dim(s: &str) -> Result<Dim, String> {
    let s = s.trim();
    if s.is_empty() || s == "1" {
        return Ok([0; 7]);
    }
    let chars: Vec<char> = s.chars().collect();
    let mut out = [0i32; 7];
    let mut i = 0usize;
    let mut sign = 1i32;
    while i < chars.len() {
        match chars[i] {
            ' ' => {
                i += 1;
            }
            '*' => {
                sign = 1;
                i += 1;
            }
            '/' => {
                sign = -1;
                i += 1;
            }
            c => {
                let name = c.to_string();
                let idx = BASES.iter().position(|b| *b == name)
                    .ok_or_else(|| format!("未知基本量纲 {}", name))?;
                i += 1;
                let mut power = 1i32;
                if i < chars.len() && chars[i] == '^' {
                    i += 1;
                    let mut neg = false;
                    if i < chars.len() && (chars[i] == '-' || chars[i] == '+') {
                        neg = chars[i] == '-';
                        i += 1;
                    }
                    let start = i;
                    while i < chars.len() && chars[i].is_ascii_digit() {
                        i += 1;
                    }
                    if start == i {
                        return Err("量纲指数缺少数字".into());
                    }
                    let raw: String = chars[start..i].iter().collect();
                    power = raw.parse::<i32>().map_err(|_| "量纲指数过大".to_string())?;
                    if neg {
                        power = -power;
                    }
                }
                out[idx] += sign * power;
            }
        }
    }
    Ok(out)
}

pub fn dim_to_string(d: &Dim) -> String {
    let mut parts = Vec::new();
    for (i, &e) in d.iter().enumerate() {
        if e == 0 {
            continue;
        }
        if e == 1 {
            parts.push(BASES[i].to_string());
        } else {
            parts.push(format!("{}^{}", BASES[i], e));
        }
    }
    if parts.is_empty() {
        "1".to_string()
    } else {
        parts.join("*")
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct DimCheck {
    pub ok: bool,
    pub lhs_dim: Dim,
    pub rhs_dim: Dim,
    pub message: String,
}

/// 推断表达式量纲。
pub fn infer(e: &Expr, env: &DimEnv) -> Result<Dim, String> {
    match e {
        Expr::Num(_) => Ok([0; 7]),
        Expr::Sym(s) => {
            // 注意：小写 e 是自然常数；大写 E 在这里按普通变量处理（如能量）
            if s == "pi" || s == "e" || s == "PI" || s == "Pi" {
                return Ok([0; 7]);
            }
            if let Some(d) = env.vars.get(s) {
                return Ok(*d);
            }
            if env.strict {
                Err(format!("未声明量纲的变量 {}", s))
            } else {
                Ok([0; 7])
            }
        }
        Expr::Neg(a) => infer(a, env),
        Expr::Add(a, b) | Expr::Sub(a, b) => {
            let da = infer(a, env)?;
            let db = infer(b, env)?;
            if da != db {
                return Err(format!(
                    "加减两侧量纲不同：{} 与 {}",
                    dim_to_string(&da),
                    dim_to_string(&db)
                ));
            }
            Ok(da)
        }
        Expr::Mul(a, b) => {
            let da = infer(a, env)?;
            let db = infer(b, env)?;
            Ok(add_dim(&da, &db))
        }
        Expr::Div(a, b) => {
            let da = infer(a, env)?;
            let db = infer(b, env)?;
            Ok(sub_dim(&da, &db))
        }
        Expr::Pow(base, exp) => {
            let db = infer(base, env)?;
            let k = crate::refute::const_rational(exp)
                .ok_or("幂指数不是有理常数")?;
            if !k.is_integer() {
                return Err("量纲分析要求整数幂指数".into());
            }
            let n = k.to_i64().ok_or("幂指数过大")?;
            let mut out = [0i32; 7];
            for i in 0..7 {
                out[i] = db[i] * n as i32;
            }
            Ok(out)
        }
        Expr::Call(name, args) => {
            let dims: Result<Vec<Dim>, String> =
                args.iter().map(|a| infer(a, env)).collect();
            let ds = dims?;
            let dimensionless = |d: &Dim| d.iter().all(|&x| x == 0);
            match (name.as_str(), ds.len()) {
                ("sin", 1) | ("cos", 1) | ("tan", 1) | ("exp", 1) | ("ln", 1)
                | ("log10", 1) | ("asin", 1) | ("acos", 1) | ("atan", 1)
                | ("sinh", 1) | ("cosh", 1) | ("tanh", 1) | ("sec", 1)
                | ("csc", 1) | ("cot", 1) => {
                    if !dimensionless(&ds[0]) {
                        return Err(format!(
                            "{} 的参数必须无量纲，实际 {}",
                            name,
                            dim_to_string(&ds[0])
                        ));
                    }
                    Ok([0; 7])
                }
                ("log", 1) => {
                    if !dimensionless(&ds[0]) {
                        return Err(format!("log 的参数必须无量纲，实际 {}", dim_to_string(&ds[0])));
                    }
                    Ok([0; 7])
                }
                ("log", 2) => {
                    if !dimensionless(&ds[0]) || !dimensionless(&ds[1]) {
                        return Err("log 的真数与底数都必须无量纲".into());
                    }
                    Ok([0; 7])
                }
                ("sqrt", 1) => {
                    let mut out = [0i32; 7];
                    for i in 0..7 {
                        if ds[0][i] % 2 != 0 {
                            return Err(format!(
                                "sqrt 的参数量纲 {} 的指数不是偶数",
                                dim_to_string(&ds[0])
                            ));
                        }
                        out[i] = ds[0][i] / 2;
                    }
                    Ok(out)
                }
                ("abs", 1) => Ok(ds[0]),
                _ => Ok([0; 7]),
            }
        }
    }
}

fn add_dim(a: &Dim, b: &Dim) -> Dim {
    let mut out = [0i32; 7];
    for i in 0..7 {
        out[i] = a[i] + b[i];
    }
    out
}
fn sub_dim(a: &Dim, b: &Dim) -> Dim {
    let mut out = [0i32; 7];
    for i in 0..7 {
        out[i] = a[i] - b[i];
    }
    out
}

/// 检查等式两侧量纲是否一致。
pub fn check_equation(lhs: &Expr, rhs: &Expr, env: &DimEnv) -> Result<DimCheck, String> {
    let dl = infer(lhs, env)?;
    let dr = infer(rhs, env)?;
    let ok = dl == dr;
    let message = if ok {
        format!("量纲一致：{}", dim_to_string(&dl))
    } else {
        format!(
            "量纲不一致：左侧 {}，右侧 {}。数学上可能恒等，但物理上不成立。",
            dim_to_string(&dl),
            dim_to_string(&dr)
        )
    };
    Ok(DimCheck { ok, lhs_dim: dl, rhs_dim: dr, message })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn ex(s: &str) -> Expr {
        parse(&format!("{} = 0", s)).unwrap().claim.lhs
    }
    fn env() -> DimEnv {
        let mut e = DimEnv::new();
        e.declare("E", parse_dim("M*L^2*T^-2").unwrap());
        e.declare("m", parse_dim("M").unwrap());
        e.declare("v", parse_dim("L/T").unwrap());
        e.declare("t", parse_dim("T").unwrap());
        e.declare("x", parse_dim("L").unwrap());
        e.declare("a", parse_dim("L/T^2").unwrap());
        e
    }

    #[test]
    fn parse_dim_basic() {
        assert_eq!(parse_dim("L/T").unwrap(), [0, 1, -1, 0, 0, 0, 0]);
        assert_eq!(parse_dim("M*L^2*T^-2").unwrap(), [1, 2, -2, 0, 0, 0, 0]);
        assert_eq!(parse_dim("1").unwrap(), [0; 7]);
        assert!(parse_dim("Q").is_err());
    }

    #[test]
    fn dim_to_string_roundtrip() {
        let d = parse_dim("M*L^2*T^-2").unwrap();
        assert_eq!(parse_dim(&dim_to_string(&d)).unwrap(), d);
    }

    #[test]
    fn kinetic_energy_correct() {
        // E = m*v^2/2 量纲一致
        let e = env();
        let r = check_equation(&ex("m*v^2/2"), &ex("E"), &e).unwrap();
        assert!(r.ok, "{}", r.message);
        assert_eq!(r.lhs_dim, parse_dim("M*L^2*T^-2").unwrap());
    }

    #[test]
    fn kinetic_energy_wrong() {
        // E = m*v 量纲不一致——这就是必须拦住的错误
        let e = env();
        let r = check_equation(&ex("m*v"), &ex("E"), &e).unwrap();
        assert!(!r.ok, "{}", r.message);
        assert!(r.message.contains("量纲不一致"));
    }

    #[test]
    fn add_requires_same_dim() {
        let e = env();
        assert!(infer(&ex("m + v"), &e).is_err());
        assert!(infer(&ex("m + 2*m"), &e).is_ok());
    }

    #[test]
    fn transcendental_requires_dimensionless() {
        let e = env();
        assert!(infer(&ex("sin(x)"), &e).is_err(), "长度不能直接进 sin");
        assert!(infer(&ex("sin(x/x)"), &e).is_ok());
        assert!(infer(&ex("exp(t)"), &e).is_err());
    }

    #[test]
    fn sqrt_dimension() {
        let e = env();
        let d = infer(&ex("sqrt(x^2)"), &e).unwrap();
        assert_eq!(d, parse_dim("L").unwrap());
        assert!(infer(&ex("sqrt(x)"), &e).is_err());
    }

    #[test]
    fn powers_scale_dimension() {
        let e = env();
        assert_eq!(infer(&ex("x^3"), &e).unwrap(), parse_dim("L^3").unwrap());
    }

    #[test]
    fn strict_mode() {
        let e = DimEnv { strict: true, ..DimEnv::new() };
        assert!(infer(&ex("unknown_var"), &e).is_err());
    }
}
