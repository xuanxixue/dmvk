//! 统一数学中间表示（Math IR）。
//!
//! 所有输入都必须解析为这里的类型；内核的其余部分只接受 Math IR，
//! 不接受任何字符串形式的"提示"或"声明的结论"。

use crate::rational::Rational;
use std::collections::BTreeMap;
use std::fmt;

/// 变量的类型（定义域）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    /// 实数
    Real,
    /// 整数
    Int,
    /// 自然数（含 0）
    Nat,
}

impl Sort {
    pub fn name(&self) -> &'static str {
        match self {
            Sort::Real => "Real",
            Sort::Int => "Int",
            Sort::Nat => "Nat",
        }
    }
    /// 判断某个精确有理数是否属于该类型
    pub fn contains_rational(&self, q: &Rational) -> bool {
        match self {
            Sort::Real => true,
            Sort::Int | Sort::Nat => q.is_integer() && (self == &Sort::Int || q.is_nonneg()),
        }
    }
}

/// 表达式树。
#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    /// 精确有理数字面量
    Num(Rational),
    /// 符号：变量或命名常量（pi, e）
    Sym(String),
    Add(Box<Expr>, Box<Expr>),
    Sub(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
    Div(Box<Expr>, Box<Expr>),
    /// 幂；指数必须可精确求值为整数才有代数语义
    Pow(Box<Expr>, Box<Expr>),
    Neg(Box<Expr>),
    /// 函数应用：sin cos tan exp ln log sqrt abs ...
    Call(String, Vec<Expr>),
}

impl Expr {
    pub fn num(n: i64) -> Expr {
        Expr::Num(Rational::from_i64(n))
    }
    pub fn sym(s: &str) -> Expr {
        Expr::Sym(s.to_string())
    }
    pub fn add(a: Expr, b: Expr) -> Expr {
        Expr::Add(Box::new(a), Box::new(b))
    }
    pub fn sub(a: Expr, b: Expr) -> Expr {
        Expr::Sub(Box::new(a), Box::new(b))
    }
    pub fn mul(a: Expr, b: Expr) -> Expr {
        Expr::Mul(Box::new(a), Box::new(b))
    }
    pub fn div(a: Expr, b: Expr) -> Expr {
        Expr::Div(Box::new(a), Box::new(b))
    }
    pub fn pow(a: Expr, b: Expr) -> Expr {
        Expr::Pow(Box::new(a), Box::new(b))
    }
    pub fn neg(a: Expr) -> Expr {
        Expr::Neg(Box::new(a))
    }
    pub fn call(f: &str, args: Vec<Expr>) -> Expr {
        Expr::Call(f.to_string(), args)
    }

    /// 收集所有出现的自由符号名
    pub fn free_symbols(&self, out: &mut BTreeMap<String, ()>) {
        match self {
            Expr::Num(_) => {}
            Expr::Sym(s) => {
                out.insert(s.clone(), ());
            }
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Pow(a, b) => {
                a.free_symbols(out);
                b.free_symbols(out);
            }
            Expr::Neg(a) => a.free_symbols(out),
            Expr::Call(_, args) => {
                for a in args {
                    a.free_symbols(out);
                }
            }
        }
    }

    /// 树上节点总数（用于复杂度上限，防止资源耗尽）
    pub fn size(&self) -> usize {
        match self {
            Expr::Num(_) | Expr::Sym(_) => 1,
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Pow(a, b) => 1 + a.size() + b.size(),
            Expr::Neg(a) => 1 + a.size(),
            Expr::Call(_, args) => 1 + args.iter().map(|a| a.size()).sum::<usize>(),
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Expr::Num(_) | Expr::Sym(_) => 1,
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::Div(a, b)
            | Expr::Pow(a, b) => 1 + a.depth().max(b.depth()),
            Expr::Neg(a) => 1 + a.depth(),
            Expr::Call(_, args) => 1 + args.iter().map(|a| a.depth()).max().unwrap_or(0),
        }
    }
}

/// 关系
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Rel {
    pub fn sym(&self) -> &'static str {
        match self {
            Rel::Eq => "=",
            Rel::Ne => "!=",
            Rel::Lt => "<",
            Rel::Le => "<=",
            Rel::Gt => ">",
            Rel::Ge => ">=",
        }
    }
    pub fn flip(&self) -> Rel {
        match self {
            Rel::Eq => Rel::Eq,
            Rel::Ne => Rel::Ne,
            Rel::Lt => Rel::Gt,
            Rel::Le => Rel::Ge,
            Rel::Gt => Rel::Lt,
            Rel::Ge => Rel::Le,
        }
    }
}

/// 一条约束（假设）
#[derive(Clone, Debug, PartialEq)]
pub struct Constraint {
    pub lhs: Expr,
    pub rel: Rel,
    pub rhs: Expr,
}

impl fmt::Display for Constraint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {} {}", self.lhs, self.rel.sym(), self.rhs)
    }
}

/// 待验证的命题。
///
/// 语义：对所有满足 `constraints` 的变量赋值（变量类型见 `ctx`），
/// 关系 `lhs rel rhs` 是否成立。
#[derive(Clone, Debug, PartialEq)]
pub struct Claim {
    pub lhs: Expr,
    pub rel: Rel,
    pub rhs: Expr,
    pub constraints: Vec<Constraint>,
}

impl fmt::Display for Claim {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {} {}", self.lhs, self.rel.sym(), self.rhs)?;
        if !self.constraints.is_empty() {
            let parts: Vec<String> = self.constraints.iter().map(|c| c.to_string()).collect();
            write!(f, "  where {}", parts.join(", "))?;
        }
        Ok(())
    }
}

/// 符号表：变量名 -> 类型。命名常量 pi / e 不在其中，由规范化层处理。
#[derive(Clone, Debug, Default)]
pub struct Ctx {
    pub vars: BTreeMap<String, Sort>,
}

impl Ctx {
    pub fn new() -> Self {
        Ctx { vars: BTreeMap::new() }
    }
    pub fn declare(&mut self, name: &str, sort: Sort) {
        self.vars.insert(name.to_string(), sort);
    }
    pub fn sort_of(&self, name: &str) -> Option<Sort> {
        self.vars.get(name).copied()
    }
    /// 未显式声明的自由符号按 Real 处理
    pub fn sort_or_real(&self, name: &str) -> Sort {
        self.sort_of(name).unwrap_or(Sort::Real)
    }
}

// ---------------------------------------------------------------- 打印

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_prec(self, f, 0)
    }
}

fn prec_of(e: &Expr) -> u8 {
    match e {
        Expr::Num(_) | Expr::Sym(_) | Expr::Call(_, _) => 90,
        Expr::Neg(_) => 80,
        Expr::Pow(_, _) => 70,
        Expr::Mul(_, _) | Expr::Div(_, _) => 60,
        Expr::Add(_, _) | Expr::Sub(_, _) => 50,
    }
}

fn fmt_prec(e: &Expr, f: &mut fmt::Formatter<'_>, min: u8) -> fmt::Result {
    let p = prec_of(e);
    let paren = p < min;
    if paren {
        write!(f, "(")?;
    }
    match e {
        Expr::Num(q) => write!(f, "{}", q)?,
        Expr::Sym(s) => write!(f, "{}", s)?,
        Expr::Add(a, b) => {
            fmt_prec(a, f, 50)?;
            write!(f, " + ")?;
            fmt_prec(b, f, 51)?;
        }
        Expr::Sub(a, b) => {
            fmt_prec(a, f, 50)?;
            write!(f, " - ")?;
            fmt_prec(b, f, 51)?;
        }
        Expr::Mul(a, b) => {
            fmt_prec(a, f, 60)?;
            write!(f, "*")?;
            fmt_prec(b, f, 61)?;
        }
        Expr::Div(a, b) => {
            fmt_prec(a, f, 60)?;
            write!(f, "/")?;
            fmt_prec(b, f, 61)?;
        }
        Expr::Pow(a, b) => {
            fmt_prec(a, f, 71)?;
            write!(f, "^")?;
            fmt_prec(b, f, 71)?;
        }
        Expr::Neg(a) => {
            write!(f, "-")?;
            fmt_prec(a, f, 81)?;
        }
        Expr::Call(name, args) => {
            write!(f, "{}(", name)?;
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", a)?;
            }
            write!(f, ")")?;
        }
    }
    if paren {
        write!(f, ")")?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_print() {
        let e = Expr::add(
            Expr::pow(Expr::sym("x"), Expr::num(2)),
            Expr::mul(Expr::num(2), Expr::sym("x")),
        );
        assert_eq!(e.to_string(), "x^2 + 2*x");
    }

    #[test]
    fn precedence_print() {
        let e = Expr::mul(
            Expr::add(Expr::sym("x"), Expr::num(1)),
            Expr::sub(Expr::sym("y"), Expr::num(2)),
        );
        assert_eq!(e.to_string(), "(x + 1)*(y - 2)");
    }

    #[test]
    fn size_depth() {
        let e = Expr::add(Expr::sym("x"), Expr::num(1));
        assert_eq!(e.size(), 3);
        assert_eq!(e.depth(), 2);
    }

    #[test]
    fn sort_membership() {
        let q = Rational::from_i64(-3);
        assert!(Sort::Real.contains_rational(&q));
        assert!(Sort::Int.contains_rational(&q));
        assert!(!Sort::Nat.contains_rational(&q));
        let half = Rational::new(crate::bigint::BigInt::one(), crate::bigint::BigInt::from_i64(2))
            .unwrap();
        assert!(!Sort::Int.contains_rational(&half));
    }
}
