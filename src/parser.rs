//! 数学输入的词法与语法分析。
//!
//! 接受的语法（DMVK-ML）：
//!
//! ```text
//! [var x : Int, n : Nat]        # 可选的变量类型声明，缺省为 Real
//! <lhs> <rel> <rhs>             # 关系：= == != < <= > >=
//! [where <c1>, <c2>, ...]       # 可选的约束
//! ```
//!
//! 一切数值字面量都被解析为精确有理数；小数 `1.5` 精确等于 `3/2`，不引入任何浮点。

use crate::ast::{Claim, Constraint, Ctx, Expr, Rel, Sort};
use crate::bigint::BigInt;
use crate::rational::Rational;

/// 输入规模上限，防止资源耗尽。
pub const MAX_INPUT_BYTES: usize = 8192;
pub const MAX_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Num(Rational),
    Ident(String),
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    LParen,
    RParen,
    Comma,
    Colon,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Eof,
}

#[derive(Clone, Debug)]
pub struct LexErr {
    pub pos: usize,
    pub msg: String,
}

fn lex(input: &str) -> Result<Vec<Tok>, LexErr> {
    let b: Vec<char> = input.chars().collect();
    let mut i = 0usize;
    let mut out = Vec::new();
    let err = |pos: usize, msg: &str| LexErr { pos, msg: msg.to_string() };

    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '#' || c == '%' {
            // 行注释
            while i < b.len() && b[i] != '\n' {
                i += 1;
            }
            continue;
        }
        match c {
            '+' => {
                out.push(Tok::Plus);
                i += 1;
            }
            '-' => {
                out.push(Tok::Minus);
                i += 1;
            }
            '*' => {
                if i + 1 < b.len() && b[i + 1] == '*' {
                    out.push(Tok::Caret);
                    i += 2;
                } else {
                    out.push(Tok::Star);
                    i += 1;
                }
            }
            '/' => {
                out.push(Tok::Slash);
                i += 1;
            }
            '^' => {
                out.push(Tok::Caret);
                i += 1;
            }
            '(' => {
                out.push(Tok::LParen);
                i += 1;
            }
            ')' => {
                out.push(Tok::RParen);
                i += 1;
            }
            ',' => {
                out.push(Tok::Comma);
                i += 1;
            }
            ':' => {
                out.push(Tok::Colon);
                i += 1;
            }
            '=' => {
                if i + 1 < b.len() && b[i + 1] == '=' {
                    i += 2;
                } else {
                    i += 1;
                }
                out.push(Tok::Eq);
            }
            '!' => {
                if i + 1 < b.len() && b[i + 1] == '=' {
                    out.push(Tok::Ne);
                    i += 2;
                } else {
                    return Err(err(i, "单独的 '!' 不是合法记号，否定用 '!='"));
                }
            }
            '<' => {
                if i + 1 < b.len() && b[i + 1] == '=' {
                    out.push(Tok::Le);
                    i += 2;
                } else {
                    out.push(Tok::Lt);
                    i += 1;
                }
            }
            '>' => {
                if i + 1 < b.len() && b[i + 1] == '=' {
                    out.push(Tok::Ge);
                    i += 2;
                } else {
                    out.push(Tok::Gt);
                    i += 1;
                }
            }
            c if c.is_ascii_digit() || c == '.' => {
                let start = i;
                let mut saw_digit = false;
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                    saw_digit = true;
                }
                if i < b.len() && b[i] == '.' {
                    // 只有后面确实跟数字才当作小数
                    if i + 1 < b.len() && b[i + 1].is_ascii_digit() {
                        i += 1;
                        while i < b.len() && b[i].is_ascii_digit() {
                            i += 1;
                            saw_digit = true;
                        }
                    } else if !saw_digit {
                        return Err(err(start, "孤立的 '.' 不是合法数字"));
                    } else {
                        // "2." 视为 2
                    }
                }
                if !saw_digit {
                    return Err(err(start, "数字缺少数码"));
                }
                let s: String = b[start..i].iter().collect();
                let q = parse_decimal_exact(&s).ok_or_else(|| err(start, "数字超出精确表示范围"))?;
                out.push(Tok::Num(q));
            }
            c if c.is_alphabetic() || c == '_' => {
                let start = i;
                while i < b.len() && (b[i].is_alphanumeric() || b[i] == '_') {
                    i += 1;
                }
                let s: String = b[start..i].iter().collect();
                out.push(Tok::Ident(s));
            }
            _ => {
                return Err(err(i, &format!("无法识别的字符 '{}'", c)));
            }
        }
    }
    out.push(Tok::Eof);
    Ok(out)
}

/// 把十进制小数精确转为有理数，不经过浮点。
fn parse_decimal_exact(s: &str) -> Option<Rational> {
    if let Some(dot) = s.find('.') {
        let int_part = &s[..dot];
        let frac_part = &s[dot + 1..];
        let digits = format!("{}{}", int_part, frac_part);
        let n = BigInt::from_dec_str(&digits)?;
        let scale = BigInt::from_i64(10i64.pow(frac_part.len() as u32));
        Rational::new(n, scale).ok()
    } else {
        let n = BigInt::from_dec_str(s)?;
        Some(Rational::new(n, BigInt::one()).ok()?)
    }
}

struct P {
    t: Vec<Tok>,
    i: usize,
    depth: usize,
}

impl P {
    fn peek(&self) -> &Tok {
        &self.t[self.i]
    }
    fn next(&mut self) -> Tok {
        let x = self.t[self.i].clone();
        if self.i + 1 < self.t.len() {
            self.i += 1;
        }
        x
    }
    fn eat(&mut self, t: Tok) -> bool {
        if self.peek() == &t {
            self.next();
            true
        } else {
            false
        }
    }
    fn expect(&mut self, t: Tok, what: &str) -> Result<(), String> {
        if self.eat(t.clone()) {
            Ok(())
        } else {
            Err(format!("期望 {}，实际为 {:?}", what, self.peek()))
        }
    }
    fn enter(&mut self) -> Result<(), String> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(format!("表达式嵌套超过上限 {}", MAX_DEPTH));
        }
        Ok(())
    }
    fn leave(&mut self) {
        self.depth -= 1;
    }

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.enter()?;
        let r = self.parse_add();
        self.leave();
        r
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            if self.eat(Tok::Plus) {
                let r = self.parse_mul()?;
                lhs = Expr::add(lhs, r);
            } else if self.eat(Tok::Minus) {
                let r = self.parse_mul()?;
                lhs = Expr::sub(lhs, r);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            if self.eat(Tok::Star) {
                let r = self.parse_unary()?;
                lhs = Expr::mul(lhs, r);
            } else if self.eat(Tok::Slash) {
                let r = self.parse_unary()?;
                lhs = Expr::div(lhs, r);
            } else {
                // 隐式乘法：2x, 2(x+1), (x+1)(x-1)
                // 关键字 where / assume / var 不能被当成乘数
                let implicit = match self.peek() {
                    Tok::Ident(id) => !matches!(id.as_str(), "where" | "assume" | "var"),
                    Tok::LParen => true,
                    _ => false,
                };
                if implicit {
                    let r = self.parse_unary()?;
                    lhs = Expr::mul(lhs, r);
                } else {
                    break;
                }
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        self.enter()?;
        let r = if self.eat(Tok::Minus) {
            let inner = self.parse_unary()?;
            Ok(Expr::neg(inner))
        } else if self.eat(Tok::Plus) {
            self.parse_unary()
        } else {
            self.parse_pow()
        };
        self.leave();
        r
    }

    fn parse_pow(&mut self) -> Result<Expr, String> {
        let base = self.parse_atom()?;
        if self.eat(Tok::Caret) {
            // 右结合；并且 -x^2 = -(x^2)
            let exp = self.parse_unary()?;
            return Ok(Expr::pow(base, exp));
        }
        Ok(base)
    }

    fn parse_atom(&mut self) -> Result<Expr, String> {
        match self.next() {
            Tok::Num(q) => Ok(Expr::Num(q)),
            Tok::Ident(name) => {
                if self.eat(Tok::LParen) {
                    let mut args = Vec::new();
                    if !self.eat(Tok::RParen) {
                        loop {
                            args.push(self.parse_expr()?);
                            if self.eat(Tok::Comma) {
                                continue;
                            }
                            self.expect(Tok::RParen, "')'")?;
                            break;
                        }
                    }
                    let fname = name.to_ascii_lowercase();
                    validate_func(&fname, args.len())?;
                    Ok(Expr::Call(fname, args))
                } else {
                    Ok(Expr::Sym(name))
                }
            }
            Tok::LParen => {
                let e = self.parse_expr()?;
                self.expect(Tok::RParen, "')'")?;
                Ok(e)
            }
            other => Err(format!("表达式中出现意外记号 {:?}", other)),
        }
    }

    fn parse_rel(&mut self) -> Result<Rel, String> {
        match self.next() {
            Tok::Eq => Ok(Rel::Eq),
            Tok::Ne => Ok(Rel::Ne),
            Tok::Lt => Ok(Rel::Lt),
            Tok::Le => Ok(Rel::Le),
            Tok::Gt => Ok(Rel::Gt),
            Tok::Ge => Ok(Rel::Ge),
            other => Err(format!("期望关系运算符，实际为 {:?}", other)),
        }
    }
}

/// 已知函数及其元数。元数不符直接判为非法输入。
pub fn validate_func(name: &str, arity: usize) -> Result<(), String> {
    let ok = match name {
        "sin" | "cos" | "tan" | "exp" | "ln" | "log10" | "sqrt" | "abs" | "asin" | "acos"
        | "atan" | "sinh" | "cosh" | "tanh" | "sec" | "csc" | "cot" => arity == 1,
        "log" => arity == 1 || arity == 2,
        "atan2" | "pow" => arity == 2,
        "min" | "max" => arity == 2,
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        Err(format!("未知函数或元数错误：{}（{} 个参数）", name, arity))
    }
}

pub struct Parsed {
    pub ctx: Ctx,
    pub claim: Claim,
}

pub fn parse(input: &str) -> Result<Parsed, String> {
    if input.len() > MAX_INPUT_BYTES {
        return Err(format!("输入超过 {} 字节上限", MAX_INPUT_BYTES));
    }
    let toks = lex(input).map_err(|e| format!("词法错误@{}: {}", e.pos, e.msg))?;
    let mut p = P { t: toks, i: 0, depth: 0 };
    let mut ctx = Ctx::new();

    // 可选的变量声明：var x : Int, n : Nat
    if let Tok::Ident(kw) = p.peek().clone() {
        if kw == "var" {
            p.next();
            loop {
                let name = match p.next() {
                    Tok::Ident(n) => n,
                    other => return Err(format!("var 后期望变量名，实际为 {:?}", other)),
                };
                p.expect(Tok::Colon, "':'")?;
                let sort = match p.next() {
                    Tok::Ident(s) => match s.as_str() {
                        "Real" | "real" | "R" => Sort::Real,
                        "Int" | "int" | "Z" => Sort::Int,
                        "Nat" | "nat" | "N" => Sort::Nat,
                        other => return Err(format!("未知类型 {}", other)),
                    },
                    other => return Err(format!("期望类型名，实际为 {:?}", other)),
                };
                ctx.declare(&name, sort);
                if !p.eat(Tok::Comma) {
                    break;
                }
            }
        }
    }

    let lhs = p.parse_expr()?;
    let rel = p.parse_rel()?;
    let rhs = p.parse_expr()?;

    let mut constraints = Vec::new();
    if let Tok::Ident(kw) = p.peek().clone() {
        if kw == "where" || kw == "assume" {
            p.next();
            loop {
                let cl = p.parse_expr()?;
                let cr = p.parse_rel()?;
                let crr = p.parse_expr()?;
                constraints.push(Constraint { lhs: cl, rel: cr, rhs: crr });
                if !p.eat(Tok::Comma) {
                    break;
                }
            }
        }
    }

    if p.peek() != &Tok::Eof {
        return Err(format!("输入末尾有多余内容：{:?}", p.peek()));
    }

    // 结构性检查
    let mut total = lhs.size() + rhs.size();
    for c in &constraints {
        total += c.lhs.size() + c.rhs.size();
    }
    if total > 2000 {
        return Err(format!("表达式规模 {} 超过上限 2000", total));
    }

    Ok(Parsed { ctx, claim: Claim { lhs, rel, rhs, constraints } })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn e(s: &str) -> Expr {
        let p = parse(&format!("{} = 0", s)).unwrap();
        p.claim.lhs
    }

    #[test]
    fn decimal_is_exact() {
        // 0.1 必须是 1/10，绝不是 0.1000000000000000055...
        assert_eq!(e("0.1").to_string(), "1/10");
        assert_eq!(e("1.5").to_string(), "3/2");
        assert_eq!(e("2.25").to_string(), "9/4");
    }

    #[test]
    fn precedence() {
        assert_eq!(e("1+2*3").to_string(), "1 + 2*3");
        assert_eq!(e("(1+2)*3").to_string(), "(1 + 2)*3");
        assert_eq!(e("-x^2").to_string(), "-(x^2)");
        assert_eq!(e("2^3^2").to_string(), "2^(3^2)");
    }

    #[test]
    fn implicit_mul() {
        assert_eq!(e("2x").to_string(), "2*x");
        assert_eq!(e("2(x+1)").to_string(), "2*(x + 1)");
        assert_eq!(e("(x+1)(x-1)").to_string(), "(x + 1)*(x - 1)");
    }

    #[test]
    fn funcs() {
        assert_eq!(e("sin(x)").to_string(), "sin(x)");
        assert!(parse("sin(x, y) = 0").is_err());
        assert!(parse("frobnicate(x) = 0").is_err());
    }

    #[test]
    fn claim_with_constraints() {
        let p = parse("(x^2-1)/(x-1) = x+1 where x != 1").unwrap();
        assert_eq!(p.claim.rel, Rel::Eq);
        assert_eq!(p.claim.constraints.len(), 1);
        assert_eq!(p.claim.constraints[0].rel, Rel::Ne);
    }

    #[test]
    fn var_decl() {
        let p = parse("var n : Nat  n + 0 = n").unwrap();
        assert_eq!(p.ctx.sort_of("n"), Some(Sort::Nat));
    }

    #[test]
    fn rejects_junk() {
        assert!(parse("x = ").is_err());
        assert!(parse("x = 1 1").is_err());
        assert!(parse("x @ y = 1").is_err());
        assert!(parse("x ! 1").is_err());
    }

    #[test]
    fn deep_nesting_rejected() {
        let s = format!("{}x{}", "(".repeat(80), ")".repeat(80));
        assert!(parse(&format!("{} = 1", s)).is_err());
    }

    #[test]
    fn comment_supported() {
        let p = parse("# 这是注释\nx = x").unwrap();
        assert_eq!(p.claim.rel, Rel::Eq);
    }
}
