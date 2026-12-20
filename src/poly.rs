//! 多元多项式环 Q[v_0, ..., v_{n-1}]，带 exp 累加器与代数重写规则。
//!
//! 单项式 `Mono` = (各变量指数, exp 累加器)。
//! exp 累加器使得 exp(a)*exp(b) = exp(a+b) 在**多项式乘法层面**自动成立，
//! 无需任何启发式改写。
//!
//! 代数重写规则 `Rewrite` 统一表达一切"平方关系"：
//!   - 毕达哥拉斯：sin(A)^2  →  1 - cos(A)^2
//!   - 根式：      sqrt(a)^2 →  a
//! 约化后得到模理想的标准形；差为零是恒等式成立的**充分**条件。

use crate::rational::Rational;
use std::collections::BTreeMap;

pub type VarId = usize;

/// 单项式展开规模上限，超过则判定层返回 UNKNOWN（而非猜测）。
pub const MAX_TERMS: usize = 20000;
/// 单个单项式的总次数上限
pub const MAX_DEGREE: u32 = 400;

// ------------------------------------------------------------------ Angle

/// 规范化角度（线性组合）：常数项 + Σ 系数·原子。
///
/// 用于 exp 的指数合并、sin/cos 的和角展开。
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Angle {
    pub constant: Rational,
    /// (原子规范名, 系数)，按名字升序且系数非零
    pub terms: Vec<(String, Rational)>,
}

impl Angle {
    pub fn zero() -> Angle {
        Angle { constant: Rational::zero(), terms: Vec::new() }
    }
    pub fn constant(c: Rational) -> Angle {
        Angle { constant: c, terms: Vec::new() }
    }
    pub fn atom(name: &str) -> Angle {
        Angle {
            constant: Rational::zero(),
            terms: vec![(name.to_string(), Rational::one())],
        }
    }
    pub fn is_zero(&self) -> bool {
        self.constant.is_zero() && self.terms.is_empty()
    }
    pub fn scale(&self, k: &Rational) -> Angle {
        if k.is_zero() {
            return Angle::zero();
        }
        let mut terms: Vec<(String, Rational)> = Vec::new();
        for (n, c) in &self.terms {
            let v = c * k;
            if !v.is_zero() {
                terms.push((n.clone(), v));
            }
        }
        Angle { constant: &self.constant * k, terms }
    }
    pub fn add(&self, o: &Angle) -> Angle {
        let mut m: BTreeMap<String, Rational> = BTreeMap::new();
        for (n, c) in self.terms.iter().chain(o.terms.iter()) {
            let e = m.entry(n.clone()).or_insert_with(Rational::zero);
            *e = &*e + c;
        }
        let terms: Vec<(String, Rational)> =
            m.into_iter().filter(|(_, c)| !c.is_zero()).collect();
        Angle { constant: &self.constant + &o.constant, terms }
    }
    pub fn neg(&self) -> Angle {
        self.scale(&Rational::from_i64(-1))
    }
    /// 是否所有系数都是整数
    pub fn all_integer(&self) -> bool {
        self.constant.is_integer() && self.terms.iter().all(|(_, c)| c.is_integer())
    }
    /// 所有系数的公分母
    pub fn common_den(&self) -> i64 {
        let mut d: i64 = self.constant.den.to_i64().unwrap_or(1);
        for (_, c) in &self.terms {
            let cd = c.den.to_i64().unwrap_or(1);
            d = lcm(d, cd);
        }
        d.max(1)
    }
    pub fn to_string_canon(&self) -> String {
        let mut parts: Vec<String> = Vec::new();
        if !self.constant.is_zero() {
            parts.push(self.constant.to_string());
        }
        for (n, c) in &self.terms {
            if c.is_one() {
                parts.push(n.clone());
            } else if *c == Rational::from_i64(-1) {
                parts.push(format!("-{}", n));
            } else {
                parts.push(format!("{}*{}", c, n));
            }
        }
        if parts.is_empty() {
            "0".to_string()
        } else {
            parts.join("+")
        }
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}
fn lcm(a: i64, b: i64) -> i64 {
    if a == 0 || b == 0 {
        return 1;
    }
    (a / gcd_i64(a, b)) * b
}

// ------------------------------------------------------------------ 变量

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VarKind {
    /// 自由变量
    Free(String),
    /// sin(A)
    Sin(Angle),
    /// cos(A)
    Cos(Angle),
    /// ln(arg)，arg 的规范名
    Ln(String),
    /// sqrt(arg)，arg 的规范名
    Root(String, u32),
    /// 无法代数处理的函数应用，当作独立符号
    Opaque(String),
}

/// 变量表：为每个出现的原子分配稳定的 VarId。
#[derive(Clone, Debug, Default)]
pub struct VarTable {
    pub kinds: Vec<VarKind>,
    map: BTreeMap<VarKind, VarId>,
}

impl VarTable {
    pub fn new() -> Self {
        VarTable { kinds: Vec::new(), map: BTreeMap::new() }
    }
    pub fn intern(&mut self, k: VarKind) -> VarId {
        if let Some(id) = self.map.get(&k) {
            return *id;
        }
        let id = self.kinds.len();
        self.kinds.push(k.clone());
        self.map.insert(k, id);
        id
    }
    pub fn free(&mut self, name: &str) -> VarId {
        self.intern(VarKind::Free(name.to_string()))
    }
    pub fn sin(&mut self, a: Angle) -> VarId {
        self.intern(VarKind::Sin(a))
    }
    pub fn cos(&mut self, a: Angle) -> VarId {
        self.intern(VarKind::Cos(a))
    }
    pub fn kind(&self, id: VarId) -> &VarKind {
        &self.kinds[id]
    }
    pub fn len(&self) -> usize {
        self.kinds.len()
    }
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }
    pub fn name(&self, id: VarId) -> String {
        match &self.kinds[id] {
            VarKind::Free(s) => s.clone(),
            VarKind::Sin(a) => format!("sin({})", a.to_string_canon()),
            VarKind::Cos(a) => format!("cos({})", a.to_string_canon()),
            VarKind::Ln(a) => format!("ln({})", a),
            VarKind::Root(a, m) => format!("root{}({})", m, a),
            VarKind::Opaque(s) => s.clone(),
        }
    }
}

// ------------------------------------------------------------------ Mono

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Mono {
    pub vars: Vec<u32>,
    pub exp: Angle,
}

impl Mono {
    pub fn one(n: usize) -> Mono {
        Mono { vars: vec![0; n], exp: Angle::zero() }
    }
    /// 把 vars 补齐到长度 n（变量表增长后对齐用）
    pub fn grow(&self, n: usize) -> Mono {
        let mut v = self.vars.clone();
        if v.len() < n {
            v.resize(n, 0);
        }
        Mono { vars: v, exp: self.exp.clone() }
    }
    pub fn total_degree(&self) -> u32 {
        self.vars.iter().sum()
    }
    pub fn is_one(&self) -> bool {
        self.vars.iter().all(|&e| e == 0) && self.exp.is_zero()
    }
}

// ------------------------------------------------------------------ Poly

#[derive(Clone, Debug, PartialEq)]
pub struct Poly {
    pub terms: BTreeMap<Mono, Rational>,
}

impl Poly {
    pub fn zero() -> Poly {
        Poly { terms: BTreeMap::new() }
    }
    /// 由 (指数向量, exp 累加器) 构造单项式多项式
    pub fn mk_mono(vars: Vec<u32>, exp: Angle) -> Poly {
        let mut t = BTreeMap::new();
        t.insert(Mono { vars, exp }, Rational::one());
        Poly { terms: t }
    }
    pub fn one(nvars: usize) -> Poly {
        let mut t = BTreeMap::new();
        t.insert(Mono::one(nvars), Rational::one());
        Poly { terms: t }
    }
    pub fn constant(c: Rational, nvars: usize) -> Poly {
        if c.is_zero() {
            return Poly::zero();
        }
        let mut t = BTreeMap::new();
        t.insert(Mono::one(nvars), c);
        Poly { terms: t }
    }
    pub fn var(v: VarId, nvars: usize) -> Poly {
        let mut m = Mono::one(nvars);
        m.vars[v] = 1;
        let mut t = BTreeMap::new();
        t.insert(m, Rational::one());
        Poly { terms: t }
    }
    /// exp(A) 作为带累加器的单项式
    pub fn exp_of(a: Angle, nvars: usize) -> Poly {
        let m = Mono { vars: vec![0; nvars], exp: a };
        let mut t = BTreeMap::new();
        t.insert(m, Rational::one());
        Poly { terms: t }
    }
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
    pub fn nterms(&self) -> usize {
        self.terms.len()
    }
    pub fn is_constant(&self) -> bool {
        self.terms.keys().all(|m| m.is_one())
    }
    /// 若为常数则取出
    pub fn as_constant(&self) -> Option<Rational> {
        if self.terms.is_empty() {
            return Some(Rational::zero());
        }
        if self.terms.len() == 1 {
            let (m, c) = self.terms.iter().next().unwrap();
            if m.is_one() {
                return Some(c.clone());
            }
        }
        None
    }

    pub fn add(&self, o: &Poly) -> Result<Poly, String> {
        let n = self.maxvars().max(o.maxvars());
        let mut t: BTreeMap<Mono, Rational> = BTreeMap::new();
        for (m, c) in self.terms.iter().chain(o.terms.iter()) {
            let e = t.entry(m.grow(n)).or_insert_with(Rational::zero);
            *e = &*e + c;
        }
        t.retain(|_, c| !c.is_zero());
        check_size(&t)?;
        Ok(Poly { terms: t })
    }
    pub fn sub(&self, o: &Poly) -> Result<Poly, String> {
        self.add(&o.neg())
    }
    pub fn neg(&self) -> Poly {
        let mut t = BTreeMap::new();
        for (m, c) in &self.terms {
            t.insert(m.clone(), -c);
        }
        Poly { terms: t }
    }
    pub fn mul(&self, o: &Poly) -> Result<Poly, String> {
        if self.is_zero() || o.is_zero() {
            return Ok(Poly::zero());
        }
        let n = self.maxvars().max(o.maxvars());
        let mut t: BTreeMap<Mono, Rational> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            let m1 = m1.grow(n);
            for (m2, c2) in &o.terms {
                let m2 = m2.grow(n);
                let mut vars = m1.vars.clone();
                for (i, e) in m2.vars.iter().enumerate() {
                    vars[i] += e;
                }
                let deg: u32 = vars.iter().sum();
                if deg > MAX_DEGREE {
                    return Err(format!("单项式次数 {} 超过上限 {}", deg, MAX_DEGREE));
                }
                let m = Mono { vars, exp: m1.exp.add(&m2.exp) };
                let c = c1 * c2;
                let e = t.entry(m).or_insert_with(Rational::zero);
                *e = &*e + &c;
                if t.len() > MAX_TERMS * 2 {
                    return Err(format!("多项式项数超过上限 {}", MAX_TERMS));
                }
            }
        }
        t.retain(|_, c| !c.is_zero());
        check_size(&t)?;
        Ok(Poly { terms: t })
    }
    pub fn scale(&self, k: &Rational) -> Poly {
        if k.is_zero() {
            return Poly::zero();
        }
        let mut t = BTreeMap::new();
        for (m, c) in &self.terms {
            t.insert(m.clone(), c * k);
        }
        Poly { terms: t }
    }
    pub fn pow(&self, e: u32) -> Result<Poly, String> {
        if e == 0 {
            let n = self.nvars();
            return Ok(Poly::one(n));
        }
        let n = self.nvars();
        let mut acc = Poly::one(n);
        let mut base = self.clone();
        let mut k = e;
        while k > 0 {
            if k & 1 == 1 {
                acc = acc.mul(&base)?;
            }
            k >>= 1;
            if k > 0 {
                base = base.mul(&base)?;
            }
        }
        Ok(acc)
    }
    fn nvars(&self) -> usize {
        self.terms.keys().next().map(|m| m.vars.len()).unwrap_or(0)
    }
    /// 所有项中 vars 的最大长度（空多项式为 0）
    pub fn maxvars(&self) -> usize {
        self.terms.keys().map(|m| m.vars.len()).max().unwrap_or(0)
    }
    /// 把所有项补齐到 n 个变量
    pub fn grow(&self, n: usize) -> Poly {
        let mut t = BTreeMap::new();
        for (m, c) in &self.terms {
            t.insert(m.grow(n), c.clone());
        }
        Poly { terms: t }
    }

    /// 按重写规则 v^k -> repl 约化。
    ///
    /// 要求 repl 中不含变量 v（否则可能不终止）。
    pub fn reduce_by(&self, rw: &Rewrite) -> Result<Poly, String> {
        let n = self.maxvars().max(rw.repl.maxvars()).max(rw.var + 1);
        let mut out = Poly::zero();
        for (m, c) in &self.terms {
            let m = m.grow(n);
            let e = m.vars[rw.var];
            let q = e / rw.power;
            let r = e % rw.power;
            let mut vars = m.vars.clone();
            vars[rw.var] = r;
            let base = Mono { vars, exp: m.exp.clone() };
            let mut term = Poly { terms: [(base, c.clone())].into_iter().collect() };
            if q > 0 {
                let rp = rw.repl.grow(n).pow(q)?;
                term = term.mul(&rp)?;
            }
            out = out.add(&term)?;
        }
        Ok(out)
    }

    /// 反复应用所有规则直到不动点。
    pub fn reduce_all(&self, rules: &[Rewrite]) -> Result<Poly, String> {
        let mut cur = self.clone();
        for _round in 0..64 {
            let mut changed = false;
            for rw in rules {
                let next = cur.reduce_by(rw)?;
                if next != cur {
                    changed = true;
                    cur = next;
                }
            }
            if !changed {
                return Ok(cur);
            }
        }
        Err("代数约化未在 64 轮内收敛".to_string())
    }
}

fn check_size(t: &BTreeMap<Mono, Rational>) -> Result<(), String> {
    if t.len() > MAX_TERMS {
        return Err(format!("多项式项数 {} 超过上限 {}", t.len(), MAX_TERMS));
    }
    Ok(())
}

/// 代数重写规则：var^power  →  repl
#[derive(Clone, Debug)]
pub struct Rewrite {
    pub var: VarId,
    pub power: u32,
    pub repl: Poly,
}

impl Poly {
    /// 规范化字符串。`lead_positive` 为真时，若首项系数为负则整体取反
    /// （用于 NonZero 条件：e≠0 与 -e≠0 等价）。
    pub fn to_string_with(&self, vt: &VarTable, lead_positive: bool) -> String {
        if self.terms.is_empty() {
            return "0".to_string();
        }
        let lead_neg = self.terms.values().next().map(|c| c.is_neg()).unwrap_or(false);
        let flip = lead_positive && lead_neg;
        let mut parts: Vec<String> = Vec::new();
        for (m, c) in &self.terms {
            let mut c = c.clone();
            if flip {
                c = -c;
            }
            let mut factors: Vec<String> = Vec::new();
            for (i, &e) in m.vars.iter().enumerate() {
                if e == 0 {
                    continue;
                }
                let nm = vt.name(i);
                if e == 1 {
                    factors.push(nm);
                } else {
                    factors.push(format!("{}^{}", nm, e));
                }
            }
            if !m.exp.is_zero() {
                factors.push(format!("exp({})", m.exp.to_string_canon()));
            }
            let body = if factors.is_empty() {
                c.to_string()
            } else if c.is_one() {
                factors.join("*")
            } else if c == Rational::from_i64(-1) {
                format!("-{}", factors.join("*"))
            } else {
                format!("{}*{}", c, factors.join("*"))
            };
            parts.push(body);
        }
        if parts.is_empty() {
            "0".to_string()
        } else {
            parts.join(" + ")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn angle_ops() {
        let a = Angle::atom("x");
        let b = Angle::atom("y");
        let s = a.add(&b);
        assert_eq!(s.to_string_canon(), "x+y");
        let n = s.neg();
        assert_eq!(n.to_string_canon(), "-x+-y");
        assert!(a.add(&a.neg()).is_zero());
    }

    #[test]
    fn angle_common_den() {
        let a = Angle {
            constant: Rational::zero(),
            terms: vec![
                ("x".into(), Rational::new(crate::bigint::BigInt::one(), crate::bigint::BigInt::from_i64(2)).unwrap()),
                ("y".into(), Rational::new(crate::bigint::BigInt::one(), crate::bigint::BigInt::from_i64(3)).unwrap()),
            ],
        };
        assert_eq!(a.common_den(), 6);
        assert!(!a.all_integer());
    }

    #[test]
    fn exp_accumulator() {
        // exp(x)*exp(y) = exp(x+y)
        let mut vt = VarTable::new();
        let _ = vt.free("x");
        let n = vt.len();
        let ex = Poly::exp_of(Angle::atom("x"), n);
        let ey = Poly::exp_of(Angle::atom("y"), n);
        let p = ex.mul(&ey).unwrap();
        assert_eq!(p.nterms(), 1);
        let m = p.terms.keys().next().unwrap();
        assert_eq!(m.exp.to_string_canon(), "x+y");
    }

    #[test]
    fn exp_cancel() {
        // exp(x)*exp(-x) = 1
        let n = 0;
        let ex = Poly::exp_of(Angle::atom("x"), n);
        let emx = Poly::exp_of(Angle::atom("x").neg(), n);
        let p = ex.mul(&emx).unwrap();
        assert_eq!(p.as_constant().unwrap().to_string(), "1");
    }

    #[test]
    fn poly_arith() {
        let mut vt = VarTable::new();
        let x = vt.free("x");
        let n = vt.len();
        let px = Poly::var(x, n);
        // (x+1)(x-1) = x^2 - 1
        let a = px.add(&Poly::one(n)).unwrap();
        let b = px.sub(&Poly::one(n)).unwrap();
        let p = a.mul(&b).unwrap();
        let expect = px.pow(2).unwrap().sub(&Poly::one(n)).unwrap();
        assert_eq!(p, expect);
    }

    #[test]
    fn pythagorean_reduce() {
        // sin^2 + cos^2 - 1 约化为 0
        let mut vt = VarTable::new();
        let a = Angle::atom("x");
        let s = vt.sin(a.clone());
        let c = vt.cos(a);
        let n = vt.len();
        let ps = Poly::var(s, n);
        let pc = Poly::var(c, n);
        let lhs = ps.pow(2).unwrap().add(&pc.pow(2).unwrap()).unwrap();
        let d = lhs.sub(&Poly::one(n)).unwrap();
        let rw = Rewrite {
            var: s,
            power: 2,
            repl: Poly::one(n).sub(&pc.pow(2).unwrap()).unwrap(),
        };
        let r = d.reduce_by(&rw).unwrap();
        assert!(r.is_zero(), "约化后应为零，实际 {:?}", r);
    }

    #[test]
    fn root_reduce() {
        // sqrt(2)^2 - 2 = 0
        let mut vt = VarTable::new();
        let r = vt.intern(VarKind::Root("2".into(), 2));
        let n = vt.len();
        let pr = Poly::var(r, n);
        let d = pr.pow(2).unwrap().sub(&Poly::constant(Rational::from_i64(2), n)).unwrap();
        let rw = Rewrite { var: r, power: 2, repl: Poly::constant(Rational::from_i64(2), n) };
        assert!(d.reduce_by(&rw).unwrap().is_zero());
    }

    #[test]
    fn degree_limit() {
        let mut vt = VarTable::new();
        let x = vt.free("x");
        let n = vt.len();
        let p = Poly::var(x, n).pow(300).unwrap();
        assert!(p.mul(&p).is_err());
    }
}
