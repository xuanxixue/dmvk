//! 规范化：把 Math IR 下降到有理函数 Q(v_0..v_{n-1})，并收集代数重写规则。
//!
//! 这一层做的是**语义保持**的改写：
//!   - 分配律展开、合并同类项（多项式层自动完成）
//!   - sin/cos 和角、倍角展开
//!   - exp(a)·exp(b) → exp(a+b)（累加器自动完成）
//!   - tan/sec/csc/cot 归约为 sin/cos
//!
//! 任何**改变定义域**的改写（尤其是约分）都不在这里发生——定义域由 `domain` 模块独立跟踪。

use crate::ast::Expr;
use crate::poly::{Angle, Mono, Poly, Rewrite, VarId, VarKind, VarTable};
use crate::rational::Rational;
use std::collections::BTreeMap;

/// 系数展开的整数倍上限（倍角递推次数）
pub const MAX_MULTIPLE: i64 = 64;

/// 有理函数 num/den。
#[derive(Clone, Debug, PartialEq)]
pub struct RatFunc {
    pub num: Poly,
    pub den: Poly,
}

impl RatFunc {
    pub fn from_poly(p: Poly) -> RatFunc {
        let n = p.maxvars();
        RatFunc { num: p, den: Poly::one(n) }
    }
    pub fn constant(q: Rational) -> RatFunc {
        let p = Poly::constant(q, 0);
        RatFunc { num: p.clone(), den: Poly::one(0) }
    }
    pub fn add(&self, o: &RatFunc) -> Result<RatFunc, String> {
        let num = self.num.mul(&o.den)?.add(&o.num.mul(&self.den)?)?;
        let den = self.den.mul(&o.den)?;
        Ok(RatFunc { num, den })
    }
    pub fn sub(&self, o: &RatFunc) -> Result<RatFunc, String> {
        let num = self.num.mul(&o.den)?.sub(&o.num.mul(&self.den)?)?;
        let den = self.den.mul(&o.den)?;
        Ok(RatFunc { num, den })
    }
    pub fn mul(&self, o: &RatFunc) -> Result<RatFunc, String> {
        Ok(RatFunc { num: self.num.mul(&o.num)?, den: self.den.mul(&o.den)? })
    }
    pub fn div(&self, o: &RatFunc) -> Result<RatFunc, String> {
        if o.num.is_zero() {
            return Err("除以恒等于零的表达式".to_string());
        }
        Ok(RatFunc { num: self.num.mul(&o.den)?, den: self.den.mul(&o.num)? })
    }
    pub fn neg(&self) -> RatFunc {
        RatFunc { num: self.num.neg(), den: self.den.clone() }
    }
    pub fn pow(&self, e: i64) -> Result<RatFunc, String> {
        if e == 0 {
            let n = self.num.maxvars().max(self.den.maxvars());
            return Ok(RatFunc { num: Poly::one(n), den: Poly::one(n) });
        }
        if e < 0 {
            if self.num.is_zero() {
                return Err("零的负幂无定义".to_string());
            }
            let r = RatFunc { num: self.den.clone(), den: self.num.clone() };
            return r.pow(-e);
        }
        let k = e as u32;
        Ok(RatFunc { num: self.num.pow(k)?, den: self.den.pow(k)? })
    }

    /// 约去分子分母的公共单项式因子与有理系数。
    ///
    /// 这**不改变**有理函数在其定义域内的值；定义域由 `domain` 模块独立记录，
    /// 因此约分不会导致 `(x^2-1)/(x-1)` 被误判为在 x=1 处也有定义。
    pub fn simplify(&self) -> RatFunc {
        let n = self.num.maxvars().max(self.den.maxvars());
        let mut num = self.num.grow(n);
        let mut den = self.den.grow(n);
        if den.is_zero() {
            return RatFunc { num, den };
        }

        // 公共变量指数
        let mut g = vec![u32::MAX; n];
        let mut any = false;
        for m in num.terms.keys().chain(den.terms.keys()) {
            any = true;
            for i in 0..n {
                g[i] = g[i].min(m.vars[i]);
            }
        }
        if any && g.iter().any(|&e| e > 0 && e != u32::MAX) {
            let strip = |p: &Poly| -> Poly {
                let mut t = BTreeMap::new();
                for (m, c) in &p.terms {
                    let mut v = m.vars.clone();
                    for i in 0..n {
                        if g[i] != u32::MAX {
                            v[i] -= g[i];
                        }
                    }
                    t.insert(Mono { vars: v, exp: m.exp.clone() }, c.clone());
                }
                Poly { terms: t }
            };
            num = strip(&num);
            den = strip(&den);
        }

        // 规范化分母首项系数为 1
        let lead = den.terms.values().next().cloned();
        if let Some(c0) = lead {
            if !c0.is_one() {
                let inv = match c0.recip() {
                    Ok(v) => v,
                    Err(_) => return RatFunc { num, den },
                };
                num = num.scale(&inv);
                den = den.scale(&inv);
            }
        }
        RatFunc { num, den }
    }
}

/// 下降结果
pub struct Lowered {
    pub vt: VarTable,
    pub rules: Vec<Rewrite>,
    pub lhs: RatFunc,
    pub rhs: RatFunc,
    /// 下降过程中遇到但未代数处理的部分（仅用于报告）
    pub opaque_notes: Vec<String>,
}

pub struct Lowerer {
    pub vt: VarTable,
    angles: Vec<Angle>,
    roots: Vec<(VarId, u32, Expr)>,
    opaque: BTreeMap<String, VarId>,
    pub notes: Vec<String>,
}

impl Lowerer {
    pub fn new() -> Lowerer {
        Lowerer {
            vt: VarTable::new(),
            angles: Vec::new(),
            roots: Vec::new(),
            opaque: BTreeMap::new(),
            notes: Vec::new(),
        }
    }

    fn n(&self) -> usize {
        self.vt.len()
    }

    fn opaque_var(&mut self, name: String) -> VarId {
        if let Some(id) = self.opaque.get(&name) {
            return *id;
        }
        let id = self.vt.intern(VarKind::Opaque(name.clone()));
        self.opaque.insert(name, id);
        id
    }

    fn trig_vars(&mut self, a: &Angle) -> (VarId, VarId) {
        let s = self.vt.sin(a.clone());
        let c = self.vt.cos(a.clone());
        if !self.angles.contains(a) {
            self.angles.push(a.clone());
        }
        (s, c)
    }

    /// 把表达式下降为有理函数。
    pub fn lower(&mut self, e: &Expr) -> Result<RatFunc, String> {
        match e {
            Expr::Num(q) => Ok(RatFunc::constant(q.clone())),

            Expr::Sym(s) => match s.as_str() {
                // e = exp(1)
                "e" | "E" => {
                    let p = Poly::exp_of(Angle::constant(Rational::one()), self.n());
                    Ok(RatFunc::from_poly(p))
                }
                // π 是超越常数，保留为独立符号
                "pi" | "PI" | "Pi" => {
                    let v = self.opaque_var("pi".to_string());
                    Ok(RatFunc::from_poly(Poly::var(v, self.n())))
                }
                _ => {
                    let v = self.vt.free(s);
                    Ok(RatFunc::from_poly(Poly::var(v, self.n())))
                }
            },

            Expr::Add(a, b) => {
                let x = self.lower(a)?;
                let y = self.lower(b)?;
                x.add(&y)
            }
            Expr::Sub(a, b) => {
                let x = self.lower(a)?;
                let y = self.lower(b)?;
                x.sub(&y)
            }
            Expr::Mul(a, b) => {
                let x = self.lower(a)?;
                let y = self.lower(b)?;
                x.mul(&y)
            }
            Expr::Div(a, b) => {
                let x = self.lower(a)?;
                let y = self.lower(b)?;
                if y.num.is_zero() {
                    return Err("除以恒等于零的表达式".to_string());
                }
                x.div(&y)
            }
            Expr::Neg(a) => Ok(self.lower(a)?.neg()),

            Expr::Pow(base, exp) => {
                // (exp(A))^B = exp(A·B)，对实数 A、B 恒成立（exp 值恒正）
                let exp_base: Option<Expr> = match &**base {
                    Expr::Call(f, args) if f == "exp" && args.len() == 1 => {
                        Some(args[0].clone())
                    }
                    Expr::Sym(s) if s == "e" || s == "E" => Some(Expr::num(1)),
                    _ => None,
                };
                if let Some(a) = exp_base {
                    let prod = Expr::mul(a, (**exp).clone());
                    let ang = self.angle_of(&prod)?;
                    let n = self.n();
                    return Ok(RatFunc::from_poly(Poly::exp_of(ang, n)));
                }

                // 指数必须是可精确求值的有理常数才做代数处理
                let q = match self.const_rational(exp) {
                    Some(q) => q,
                    None => {
                        // 符号指数：降为独立符号，不做任何代数推断
                        let key = format!("pow({},{})", canon(base), canon(exp));
                        self.notes.push(format!("符号指数，降为独立符号：{}", key));
                        let v = self.opaque_var(key);
                        let n = self.n();
                        return Ok(RatFunc::from_poly(Poly::var(v, n)));
                    }
                };
                let b = self.lower(base)?;
                if q.is_integer() {
                    let k = q
                        .to_i64()
                        .ok_or_else(|| "整数指数幅度过大".to_string())?;
                    if k.abs() > MAX_MULTIPLE {
                        return Err(format!("整数指数 {} 超过上限 {}", k, MAX_MULTIPLE));
                    }
                    return b.pow(k);
                }
                // 分数指数 p/q：引入 q 次根变量
                let p = q.num.to_i64().ok_or("分数指数分子过大")?;
                let m = q.den.to_i64().ok_or("分数指数分母过大")?;
                if m.abs() > 8 || m < 0 {
                    return Err(format!("根指数 {} 超出支持范围", m));
                }
                let root_expr = (**base).clone();
                let name = canon(base);
                let v = self.vt.intern(VarKind::Root(name, m as u32));
                self.roots.push((v, m as u32, root_expr));
                let n = self.n();
                let rp = RatFunc::from_poly(Poly::var(v, n));
                rp.pow(p)
            }

            Expr::Call(name, args) => self.lower_call(name, args),
        }
    }

    fn lower_call(&mut self, name: &str, args: &[Expr]) -> Result<RatFunc, String> {
        // 注意：n 必须在 intern 新变量**之后**取，否则 Poly::var 会越界。
        match name {
            "sin" | "cos" => {
                let a = self.angle_of(&args[0])?;
                let (s, c) = self.sincos_of_angle(&a)?;
                Ok(RatFunc::from_poly(if name == "sin" { s } else { c }))
            }
            "tan" => {
                let a = self.angle_of(&args[0])?;
                let (s, c) = self.sincos_of_angle(&a)?;
                RatFunc::from_poly(s).div(&RatFunc::from_poly(c))
            }
            "cot" => {
                let a = self.angle_of(&args[0])?;
                let (s, c) = self.sincos_of_angle(&a)?;
                RatFunc::from_poly(c).div(&RatFunc::from_poly(s))
            }
            "sec" => {
                let a = self.angle_of(&args[0])?;
                let (_, c) = self.sincos_of_angle(&a)?;
                RatFunc::constant(Rational::one()).div(&RatFunc::from_poly(c))
            }
            "csc" => {
                let a = self.angle_of(&args[0])?;
                let (s, _) = self.sincos_of_angle(&a)?;
                RatFunc::constant(Rational::one()).div(&RatFunc::from_poly(s))
            }
            "exp" => {
                let a = self.angle_of(&args[0])?;
                let n = self.n();
                Ok(RatFunc::from_poly(Poly::exp_of(a, n)))
            }
            "ln" => {
                let key = canon(&args[0]);
                let v = self.vt.intern(VarKind::Ln(key));
                let n = self.n();
                Ok(RatFunc::from_poly(Poly::var(v, n)))
            }
            "log10" => {
                let key = canon(&args[0]);
                let v = self.vt.intern(VarKind::Ln(key));
                let ten = self.vt.intern(VarKind::Ln("10".to_string()));
                let n = self.n();
                RatFunc::from_poly(Poly::var(v, n))
                    .div(&RatFunc::from_poly(Poly::var(ten, n)))
            }
            "log" if args.len() == 1 => {
                let key = canon(&args[0]);
                let v = self.vt.intern(VarKind::Ln(key));
                let ten = self.vt.intern(VarKind::Ln("10".to_string()));
                let n = self.n();
                RatFunc::from_poly(Poly::var(v, n))
                    .div(&RatFunc::from_poly(Poly::var(ten, n)))
            }
            "log" => {
                let ka = canon(&args[0]);
                let kb = canon(&args[1]);
                let va = self.vt.intern(VarKind::Ln(ka));
                let vb = self.vt.intern(VarKind::Ln(kb));
                let n = self.n();
                RatFunc::from_poly(Poly::var(va, n))
                    .div(&RatFunc::from_poly(Poly::var(vb, n)))
            }
            "sqrt" => {
                let name = canon(&args[0]);
                let v = self.vt.intern(VarKind::Root(name, 2));
                self.roots.push((v, 2, args[0].clone()));
                let n = self.n();
                Ok(RatFunc::from_poly(Poly::var(v, n)))
            }
            "pow" => {
                let q = self
                    .const_rational(&args[1])
                    .ok_or_else(|| "pow 的指数不是有理常数".to_string())?;
                let b = self.lower(&args[0])?;
                if q.is_integer() {
                    let k = q.to_i64().ok_or("pow 指数过大")?;
                    b.pow(k)
                } else {
                    let name = canon(&args[0]);
                    let m = q.den.to_i64().ok_or("根指数过大")?;
                    let p = q.num.to_i64().ok_or("根指数分子过大")?;
                    if m.abs() > 8 {
                        return Err(format!("根指数 {} 超出支持范围", m));
                    }
                    let v = self.vt.intern(VarKind::Root(name, m as u32));
                    self.roots.push((v, m as u32, args[0].clone()));
                    let n = self.n();
                    RatFunc::from_poly(Poly::var(v, n)).pow(p)
                }
            }
            other => {
                let key = format!("{}({})", other, canon_args(args));
                self.notes.push(format!("未代数处理的函数：{}", key));
                let v = self.opaque_var(key);
                let n = self.n();
                Ok(RatFunc::from_poly(Poly::var(v, n)))
            }
        }
    }

    /// 若表达式是纯有理常数则求值
    pub fn const_rational(&self, e: &Expr) -> Option<Rational> {
        match e {
            Expr::Num(q) => Some(q.clone()),
            Expr::Neg(a) => Some(-self.const_rational(a)?),
            Expr::Add(a, b) => Some(&self.const_rational(a)? + &self.const_rational(b)?),
            Expr::Sub(a, b) => Some(&self.const_rational(a)? - &self.const_rational(b)?),
            Expr::Mul(a, b) => Some(&self.const_rational(a)? * &self.const_rational(b)?),
            Expr::Div(a, b) => {
                let d = self.const_rational(b)?;
                if d.is_zero() {
                    return None;
                }
                Some(&self.const_rational(a)? / &d)
            }
            Expr::Pow(a, b) => {
                let x = self.const_rational(a)?;
                let k = self.const_rational(b)?;
                if !k.is_integer() {
                    return None;
                }
                x.pow(k.to_i64()?).ok()
            }
            _ => None,
        }
    }

    /// 把表达式规范化为角度（线性组合）。
    pub fn angle_of(&self, e: &Expr) -> Result<Angle, String> {
        match e {
            Expr::Num(q) => Ok(Angle::constant(q.clone())),
            Expr::Add(a, b) => Ok(self.angle_of(a)?.add(&self.angle_of(b)?)),
            Expr::Sub(a, b) => {
                let x = self.angle_of(a)?;
                let y = self.angle_of(b)?;
                Ok(x.add(&y.neg()))
            }
            Expr::Neg(a) => Ok(self.angle_of(a)?.neg()),
            Expr::Mul(a, b) => {
                if let Some(k) = self.const_rational(a) {
                    return Ok(self.angle_of(b)?.scale(&k));
                }
                if let Some(k) = self.const_rational(b) {
                    return Ok(self.angle_of(a)?.scale(&k));
                }
                Ok(Angle::atom(&canon(e)))
            }
            Expr::Div(a, b) => {
                if let Some(k) = self.const_rational(b) {
                    if k.is_zero() {
                        return Err("角度表达式除以零".to_string());
                    }
                    return Ok(self.angle_of(a)?.scale(&k.recip()?));
                }
                Ok(Angle::atom(&canon(e)))
            }
            _ => Ok(Angle::atom(&canon(e))),
        }
    }

    /// sin/cos 的和角与倍角展开。
    pub fn sincos_of_angle(&mut self, a: &Angle) -> Result<(Poly, Poly), String> {
        if a.is_zero() {
            let n = self.n();
            return Ok((Poly::zero(), Poly::one(n)));
        }

        // 纯 π 倍数：整数倍与半整数倍可精确求值
        if a.terms.len() == 1 && a.terms[0].0 == "pi" && a.constant.is_zero() {
            let n = self.n();
            if let Some((s, c)) = pi_multiple(&a.terms[0].1, n) {
                return Ok((s, c));
            }
        }

        // 分数系数：整体降为独立原子，不做展开
        if !a.all_integer() {
            let (sv, cv) = self.trig_vars(a);
            let n = self.n();
            return Ok((Poly::var(sv, n), Poly::var(cv, n)));
        }

        if a.terms.is_empty() {
            // 纯有理弧度常数（超越数），降为独立原子
            let (sv, cv) = self.trig_vars(a);
            let n = self.n();
            return Ok((Poly::var(sv, n), Poly::var(cv, n)));
        }

        // 拆出第一个原子，其余递归
        let (name, k) = a.terms[0].clone();
        let kk = k.to_i64().ok_or("角度系数过大")?;
        if kk.abs() > MAX_MULTIPLE {
            return Err(format!("角度整数倍 {} 超过上限 {}", kk, MAX_MULTIPLE));
        }
        let rest = Angle { constant: a.constant.clone(), terms: a.terms[1..].to_vec() };

        let atom = Angle::atom(&name);
        let (sv, cv) = self.trig_vars(&atom);
        let n = self.n();
        let s0 = Poly::var(sv, n);
        let c0 = Poly::var(cv, n);
        let (s1, c1) = multiple(kk, &s0, &c0)?;

        let (s2, c2) = if rest.is_zero() {
            (Poly::zero(), Poly::one(n))
        } else {
            self.sincos_of_angle(&rest)?
        };

        // sin(A+B) = sinA cosB + cosA sinB
        // cos(A+B) = cosA cosB - sinA sinB
        let s = s1.mul(&c2)?.add(&c1.mul(&s2)?)?;
        let c = c1.mul(&c2)?.sub(&s1.mul(&s2)?)?;
        Ok((s, c))
    }

    /// 生成全部重写规则。
    pub fn build_rules(&mut self) -> Result<Vec<Rewrite>, String> {
        // 先下降所有根式的被开方数——这一步可能新增变量，
        // 因此必须先做完再统一确定变量总数 n。
        let roots = self.roots.clone();
        let mut root_polys: Vec<(VarId, u32, Poly)> = Vec::new();
        for (v, m, expr) in roots {
            let rf = self.lower(&expr)?;
            root_polys.push((v, m, rf.num));
        }

        let n = self.n();
        let mut rules = Vec::new();

        // 毕达哥拉斯：sin(A)^2 -> 1 - cos(A)^2
        for a in self.angles.clone() {
            let (s, c) = self.trig_vars(&a);
            let pc = Poly::var(c, n);
            let repl = Poly::one(n).sub(&pc.pow(2)?)?;
            rules.push(Rewrite { var: s, power: 2, repl });
        }

        // 根式：root_m(a)^m -> a
        for (v, m, p) in root_polys {
            rules.push(Rewrite { var: v, power: m, repl: p.grow(n) });
        }

        Ok(rules)
    }
}

/// sin(k·a), cos(k·a) 的倍角递推
fn multiple(k: i64, s: &Poly, c: &Poly) -> Result<(Poly, Poly), String> {
    let n = s.maxvars().max(c.maxvars());
    if k == 0 {
        return Ok((Poly::zero(), Poly::one(n)));
    }
    let neg = k < 0;
    let k = k.abs();
    if k > MAX_MULTIPLE {
        return Err(format!("倍角系数 {} 超过上限 {}", k, MAX_MULTIPLE));
    }
    let mut sn = Poly::zero();
    let mut cn = Poly::one(n);
    for _ in 0..k {
        let new_sn = sn.mul(c)?.add(&cn.mul(s)?)?;
        let new_cn = cn.mul(c)?.sub(&sn.mul(s)?)?;
        sn = new_sn;
        cn = new_cn;
    }
    if neg {
        sn = sn.neg();
    }
    Ok((sn, cn))
}

/// sin(kπ), cos(kπ) 的精确值。k 的分母只支持 1 或 2。
fn pi_multiple(k: &Rational, n: usize) -> Option<(Poly, Poly)> {
    let p = k.num.to_i64()?;
    let q = k.den.to_i64()?;
    let one = Poly::one(n);
    let zero = Poly::zero();
    if q == 1 {
        let even = p.rem_euclid(2) == 0;
        let c = if even { one.clone() } else { one.neg() };
        return Some((zero, c));
    }
    if q == 2 {
        let r = p.rem_euclid(4);
        let s = match r {
            0 => zero.clone(),
            1 => one.clone(),
            2 => zero.clone(),
            _ => one.neg(),
        };
        let c = match r {
            0 => one.clone(),
            1 => zero.clone(),
            2 => one.neg(),
            _ => zero.clone(),
        };
        return Some((s, c));
    }
    None
}

// ------------------------------------------------------------------ 规范名

fn canon_args(args: &[Expr]) -> String {
    args.iter().map(canon).collect::<Vec<_>>().join(",")
}

/// 表达式的规范字符串（交换律排序 + 有理因子前置）。
pub fn canon(e: &Expr) -> String {
    match e {
        Expr::Num(q) => q.to_string(),
        Expr::Sym(s) => s.clone(),
        Expr::Add(a, b) => {
            let x = canon(a);
            let y = canon(b);
            if x <= y {
                format!("({}+{})", x, y)
            } else {
                format!("({}+{})", y, x)
            }
        }
        Expr::Mul(a, b) => {
            let x = canon(a);
            let y = canon(b);
            // 有理常数因子前置
            let is_num = |s: &str| {
                s.chars().all(|c| c.is_ascii_digit() || c == '/' || c == '-')
                    && s.chars().next().map(|c| c.is_ascii_digit() || c == '-').unwrap_or(false)
            };
            if is_num(&x) || (!is_num(&y) && x <= y) {
                format!("({}*{})", x, y)
            } else {
                format!("({}*{})", y, x)
            }
        }
        Expr::Sub(a, b) => format!("({}-{})", canon(a), canon(b)),
        Expr::Div(a, b) => format!("({}/{})", canon(a), canon(b)),
        Expr::Pow(a, b) => format!("({}^{})", canon(a), canon(b)),
        Expr::Neg(a) => format!("(-{})", canon(a)),
        Expr::Call(f, args) => format!("{}({})", f, canon_args(args)),
    }
}

pub fn lower_claim(lhs: &Expr, rhs: &Expr) -> Result<Lowered, String> {
    let mut lw = Lowerer::new();
    let l = lw.lower(lhs)?;
    let r = lw.lower(rhs)?;
    let rules = lw.build_rules()?;
    let n = lw.n();
    let l = RatFunc {
        num: l.num.grow(n),
        den: l.den.grow(n),
    }
    .simplify();
    let r = RatFunc {
        num: r.num.grow(n),
        den: r.den.grow(n),
    }
    .simplify();
    Ok(Lowered {
        vt: lw.vt,
        rules,
        lhs: l,
        rhs: r,
        opaque_notes: lw.notes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn claim(s: &str) -> (Expr, Expr) {
        let p = parse(s).unwrap();
        (p.claim.lhs, p.claim.rhs)
    }

    fn is_zero_diff(s: &str) -> bool {
        let (l, r) = claim(s);
        let lo = lower_claim(&l, &r).unwrap();
        let n = lo.vt.len();
        let a = &lo.lhs;
        let b = &lo.rhs;
        let d = a
            .num
            .mul(&b.den)
            .unwrap()
            .sub(&b.num.mul(&a.den).unwrap())
            .unwrap()
            .grow(n);
        d.reduce_all(&lo.rules).unwrap().is_zero()
    }

    #[test]
    fn pythagorean() {
        assert!(is_zero_diff("sin(x)^2 + cos(x)^2 = 1"));
    }

    #[test]
    fn double_angle() {
        assert!(is_zero_diff("sin(2*x) = 2*sin(x)*cos(x)"));
        assert!(is_zero_diff("cos(2*x) = cos(x)^2 - sin(x)^2"));
    }

    #[test]
    fn angle_sum() {
        assert!(is_zero_diff("sin(x+y) = sin(x)*cos(y) + cos(x)*sin(y)"));
        assert!(is_zero_diff("cos(x-y) = cos(x)*cos(y) + sin(x)*sin(y)"));
    }

    #[test]
    fn rational_cancel_is_algebraic() {
        // 代数上交叉相乘后为零；定义域问题由 domain 模块单独负责
        assert!(is_zero_diff("(x^2-1)/(x-1) = x+1"));
    }

    #[test]
    fn exp_merge() {
        assert!(is_zero_diff("exp(x)*exp(y) = exp(x+y)"));
        assert!(is_zero_diff("exp(x)*exp(-x) = 1"));
        assert!(is_zero_diff("exp(2*x) = exp(x)^2"));
    }

    #[test]
    fn euler_e() {
        // e 识别为 exp(1)
        assert!(is_zero_diff("e = exp(1)"));
        assert!(is_zero_diff("e^x = exp(x)"));
    }

    #[test]
    fn sqrt_reduce() {
        assert!(is_zero_diff("sqrt(2)^2 = 2"));
        assert!(is_zero_diff("sqrt(x+1)^2 = x+1"));
        assert!(is_zero_diff("(x^(1/2))^2 = x"));
    }

    #[test]
    fn pi_exact() {
        assert!(is_zero_diff("sin(pi) = 0"));
        assert!(is_zero_diff("cos(pi) = -1"));
        assert!(is_zero_diff("sin(pi/2) = 1"));
        assert!(is_zero_diff("cos(2*pi) = 1"));
    }

    #[test]
    fn tan_rewrite() {
        assert!(is_zero_diff("tan(x)*cos(x) = sin(x)"));
        assert!(is_zero_diff("1 + tan(x)^2 = 1/cos(x)^2"));
    }

    #[test]
    fn log_ratio() {
        assert!(is_zero_diff("log(x, 10) = ln(x)/ln(10)"));
    }

    #[test]
    fn non_identity_detected() {
        assert!(!is_zero_diff("sin(x)^2 + cos(x)^2 = 2"));
        assert!(!is_zero_diff("x^2 = x"));
    }

    #[test]
    fn opaque_recorded() {
        let (l, r) = claim("asin(x) = asin(x)");
        let lo = lower_claim(&l, &r).unwrap();
        assert!(!lo.opaque_notes.is_empty());
    }

    #[test]
    fn division_by_zero_rejected() {
        let (l, r) = claim("1/0 = 1");
        assert!(lower_claim(&l, &r).is_err());
    }
}
