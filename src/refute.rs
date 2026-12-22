//! 严格区间求值与反例搜索。
//!
//! 反例搜索的规则：
//!   1. 只在**两侧共同定义域**内找点——定义域之外不是反例。
//!   2. 只在**满足全部显式约束**的点上找。
//!   3. 区间必须**严格不含 0** 才算反例；区间含 0 时不下结论。
//!   4. 找不到反例**不等于**命题成立——那是 UNKNOWN，不是 PROVEN。

use crate::ast::{Claim, Constraint, Ctx, Expr, Rel, Sort};
use crate::bigint::BigInt;
use crate::interval::{rational_to_iv, Iv};
use crate::rational::Rational;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq)]
pub enum EvalErr {
    /// 该点不在定义域内（除数为零、对数真数非正等）
    DomainViolation(String),
    /// 当前无法严格求值（不支持的函数等）
    Unsupported(String),
    /// 变量未赋值
    Unbound(String),
}

type EvalResult = Result<Iv, EvalErr>;

/// 区间求值。env 给出自由变量的严格区间包络。
pub fn eval_iv(e: &Expr, env: &BTreeMap<String, Iv>) -> EvalResult {
    match e {
        Expr::Num(q) => {
            rational_to_iv(q).ok_or_else(|| EvalErr::Unsupported("有理数超出 f64 范围".into()))
        }

        Expr::Sym(s) => match s.as_str() {
            "pi" | "PI" | "Pi" => Ok(Iv::pi()),
            "e" | "E" => Iv::exact(1.0)
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp(1) 无法包络".into())),
            _ => env
                .get(s)
                .copied()
                .ok_or_else(|| EvalErr::Unbound(s.clone())),
        },

        Expr::Add(a, b) => Ok(eval_iv(a, env)?.add(&eval_iv(b, env)?)),
        Expr::Sub(a, b) => Ok(eval_iv(a, env)?.sub(&eval_iv(b, env)?)),
        Expr::Mul(a, b) => Ok(eval_iv(a, env)?.mul(&eval_iv(b, env)?)),
        Expr::Neg(a) => Ok(eval_iv(a, env)?.neg()),

        Expr::Div(a, b) => {
            let x = eval_iv(a, env)?;
            let y = eval_iv(b, env)?;
            x.div(&y)
                .ok_or_else(|| EvalErr::DomainViolation("除数可能为零".into()))
        }

        Expr::Pow(base, exp) => {
            let b = eval_iv(base, env)?;
            // 指数为精确有理常数
            if let Some(q) = const_rational(exp) {
                if q.is_integer() {
                    let k = q.to_i64().ok_or_else(|| {
                        EvalErr::Unsupported("指数幅度过大".into())
                    })?;
                    if k < 0 && b.contains_zero() {
                        return Err(EvalErr::DomainViolation("零的负幂无定义".into()));
                    }
                    return b
                        .pow_int(k)
                        .ok_or_else(|| EvalErr::Unsupported("整数幂无法包络".into()));
                }
                // 分数幂 p/q：走 exp((p/q)·ln b)，要求 b > 0
                if b.lo <= 0.0 {
                    return Err(EvalErr::DomainViolation("分数幂要求底数为正".into()));
                }
                let k = rational_to_iv(&q)
                    .ok_or_else(|| EvalErr::Unsupported("指数无法包络".into()))?;
                let lnb = b
                    .ln()
                    .ok_or_else(|| EvalErr::DomainViolation("对数要求真数为正".into()))?;
                return k
                    .mul(&lnb)
                    .exp()
                    .ok_or_else(|| EvalErr::Unsupported("分数幂无法包络".into()));
            }
            // 符号指数
            if b.lo <= 0.0 {
                return Err(EvalErr::DomainViolation("符号指数要求底数为正".into()));
            }
            let x = eval_iv(exp, env)?;
            let lnb = b
                .ln()
                .ok_or_else(|| EvalErr::DomainViolation("对数要求真数为正".into()))?;
            x.mul(&lnb)
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("符号指数无法包络".into()))
        }

        Expr::Call(name, args) => eval_call(name, args, env),
    }
}

fn eval_call(name: &str, args: &[Expr], env: &BTreeMap<String, Iv>) -> EvalResult {
    match (name, args.len()) {
        ("sin", 1) => eval_iv(&args[0], env)?
            .sin()
            .ok_or_else(|| EvalErr::Unsupported("sin 无法包络".into())),
        ("cos", 1) => eval_iv(&args[0], env)?
            .cos()
            .ok_or_else(|| EvalErr::Unsupported("cos 无法包络".into())),
        ("tan", 1) => {
            let a = eval_iv(&args[0], env)?;
            let s = a
                .sin()
                .ok_or_else(|| EvalErr::Unsupported("sin 无法包络".into()))?;
            let c = a
                .cos()
                .ok_or_else(|| EvalErr::Unsupported("cos 无法包络".into()))?;
            s.div(&c)
                .ok_or_else(|| EvalErr::DomainViolation("tan 在 cos=0 处无定义".into()))
        }
        ("cot", 1) => {
            let a = eval_iv(&args[0], env)?;
            let s = a
                .sin()
                .ok_or_else(|| EvalErr::Unsupported("sin 无法包络".into()))?;
            let c = a
                .cos()
                .ok_or_else(|| EvalErr::Unsupported("cos 无法包络".into()))?;
            c.div(&s)
                .ok_or_else(|| EvalErr::DomainViolation("cot 在 sin=0 处无定义".into()))
        }
        ("sec", 1) => {
            let c = eval_iv(&args[0], env)?
                .cos()
                .ok_or_else(|| EvalErr::Unsupported("cos 无法包络".into()))?;
            Iv::one()
                .div(&c)
                .ok_or_else(|| EvalErr::DomainViolation("sec 在 cos=0 处无定义".into()))
        }
        ("csc", 1) => {
            let s = eval_iv(&args[0], env)?
                .sin()
                .ok_or_else(|| EvalErr::Unsupported("sin 无法包络".into()))?;
            Iv::one()
                .div(&s)
                .ok_or_else(|| EvalErr::DomainViolation("csc 在 sin=0 处无定义".into()))
        }
        ("exp", 1) => eval_iv(&args[0], env)?
            .exp()
            .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into())),
        ("ln", 1) => {
            let a = eval_iv(&args[0], env)?;
            if a.lo <= 0.0 {
                return Err(EvalErr::DomainViolation("ln 要求真数为正".into()));
            }
            a.ln()
                .ok_or_else(|| EvalErr::Unsupported("ln 无法包络".into()))
        }
        ("log10", 1) => {
            let a = eval_iv(&args[0], env)?;
            if a.lo <= 0.0 {
                return Err(EvalErr::DomainViolation("log10 要求真数为正".into()));
            }
            let l = a
                .ln()
                .ok_or_else(|| EvalErr::Unsupported("ln 无法包络".into()))?;
            let l10 = Iv::exact(10.0)
                .ln()
                .ok_or_else(|| EvalErr::Unsupported("ln(10) 无法包络".into()))?;
            l.div(&l10)
                .ok_or_else(|| EvalErr::Unsupported("log10 无法包络".into()))
        }
        ("log", 1) => {
            let a = eval_iv(&args[0], env)?;
            if a.lo <= 0.0 {
                return Err(EvalErr::DomainViolation("log 要求真数为正".into()));
            }
            let l = a
                .ln()
                .ok_or_else(|| EvalErr::Unsupported("ln 无法包络".into()))?;
            let l10 = Iv::exact(10.0)
                .ln()
                .ok_or_else(|| EvalErr::Unsupported("ln(10) 无法包络".into()))?;
            l.div(&l10)
                .ok_or_else(|| EvalErr::Unsupported("log 无法包络".into()))
        }
        ("log", 2) => {
            let a = eval_iv(&args[0], env)?;
            let b = eval_iv(&args[1], env)?;
            if a.lo <= 0.0 || b.lo <= 0.0 {
                return Err(EvalErr::DomainViolation("log 要求真数与底数为正".into()));
            }
            let one = Iv::one();
            if b.sub(&one).contains_zero() {
                return Err(EvalErr::DomainViolation("log 底数不能为 1".into()));
            }
            let la = a
                .ln()
                .ok_or_else(|| EvalErr::Unsupported("ln 无法包络".into()))?;
            let lb = b
                .ln()
                .ok_or_else(|| EvalErr::Unsupported("ln 无法包络".into()))?;
            la.div(&lb)
                .ok_or_else(|| EvalErr::Unsupported("log 无法包络".into()))
        }
        ("sqrt", 1) => {
            let a = eval_iv(&args[0], env)?;
            if a.lo < 0.0 {
                return Err(EvalErr::DomainViolation("sqrt 要求被开方数非负".into()));
            }
            a.sqrt()
                .ok_or_else(|| EvalErr::Unsupported("sqrt 无法包络".into()))
        }
        ("abs", 1) => {
            let a = eval_iv(&args[0], env)?;
            if a.lo >= 0.0 {
                Ok(a)
            } else if a.hi <= 0.0 {
                Ok(a.neg())
            } else {
                Ok(Iv { lo: 0.0, hi: a.lo.abs().max(a.hi.abs()) })
            }
        }
        ("sinh", 1) => {
            let a = eval_iv(&args[0], env)?;
            let ea = a
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into()))?;
            let ena = a
                .neg()
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into()))?;
            Ok(ea.sub(&ena).mul(&Iv::exact(0.5)))
        }
        ("cosh", 1) => {
            let a = eval_iv(&args[0], env)?;
            let ea = a
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into()))?;
            let ena = a
                .neg()
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into()))?;
            Ok(ea.add(&ena).mul(&Iv::exact(0.5)))
        }
        ("tanh", 1) => {
            let a = eval_iv(&args[0], env)?;
            let ea = a
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into()))?;
            let ena = a
                .neg()
                .exp()
                .ok_or_else(|| EvalErr::Unsupported("exp 无法包络".into()))?;
            ea.sub(&ena)
                .div(&ea.add(&ena))
                .ok_or_else(|| EvalErr::Unsupported("tanh 无法包络".into()))
        }
        _ => Err(EvalErr::Unsupported(format!("函数 {} 无法严格求值", name))),
    }
}

/// 精确有理求值。用于不含超越函数的表达式——比区间更严格，
/// 且能区分"恰好等于零"与"区间跨零"。
pub fn eval_exact(e: &Expr, env: &BTreeMap<String, Rational>) -> Result<Rational, EvalErr> {
    match e {
        Expr::Num(q) => Ok(q.clone()),
        Expr::Sym(s) => match s.as_str() {
            "pi" | "PI" | "Pi" | "e" | "E" => {
                Err(EvalErr::Unsupported("超越常数无法精确表示".into()))
            }
            _ => env
                .get(s)
                .cloned()
                .ok_or_else(|| EvalErr::Unbound(s.clone())),
        },
        Expr::Add(a, b) => Ok(&eval_exact(a, env)? + &eval_exact(b, env)?),
        Expr::Sub(a, b) => Ok(&eval_exact(a, env)? - &eval_exact(b, env)?),
        Expr::Mul(a, b) => Ok(&eval_exact(a, env)? * &eval_exact(b, env)?),
        Expr::Neg(a) => Ok(-eval_exact(a, env)?),
        Expr::Div(a, b) => {
            let d = eval_exact(b, env)?;
            if d.is_zero() {
                return Err(EvalErr::DomainViolation("除数为零".into()));
            }
            Ok(&eval_exact(a, env)? / &d)
        }
        Expr::Pow(base, exp) => {
            let b = eval_exact(base, env)?;
            let q = const_rational(exp)
                .ok_or_else(|| EvalErr::Unsupported("指数不是有理常数".into()))?;
            if !q.is_integer() {
                return Err(EvalErr::Unsupported("分数指数不作精确求值".into()));
            }
            let k = q
                .to_i64()
                .ok_or_else(|| EvalErr::Unsupported("指数幅度过大".into()))?;
            if k < 0 && b.is_zero() {
                return Err(EvalErr::DomainViolation("零的负幂无定义".into()));
            }
            b.pow(k).map_err(|e| EvalErr::Unsupported(e))
        }
        Expr::Call(name, args) => {
            if name == "sqrt" && args.len() == 1 {
                let a = eval_exact(&args[0], env)?;
                if a.is_neg() {
                    return Err(EvalErr::DomainViolation("sqrt 要求被开方数非负".into()));
                }
                if a.num.is_perfect_square() && a.den.is_perfect_square() {
                    let r = Rational::new(a.num.isqrt(), a.den.isqrt())
                        .map_err(|e| EvalErr::Unsupported(e))?;
                    return Ok(r);
                }
                return Err(EvalErr::Unsupported("无理数无法精确表示".into()));
            }
            if name == "abs" && args.len() == 1 {
                return Ok(eval_exact(&args[0], env)?.abs());
            }
            Err(EvalErr::Unsupported(format!("函数 {} 无法精确求值", name)))
        }
    }
}

/// 纯有理常数求值（不涉及变量）
pub fn const_rational(e: &Expr) -> Option<Rational> {
    match e {
        Expr::Num(q) => Some(q.clone()),
        Expr::Neg(a) => Some(-const_rational(a)?),
        Expr::Add(a, b) => Some(&const_rational(a)? + &const_rational(b)?),
        Expr::Sub(a, b) => Some(&const_rational(a)? - &const_rational(b)?),
        Expr::Mul(a, b) => Some(&const_rational(a)? * &const_rational(b)?),
        Expr::Div(a, b) => {
            let d = const_rational(b)?;
            if d.is_zero() {
                return None;
            }
            Some(&const_rational(a)? / &d)
        }
        Expr::Pow(a, b) => {
            let x = const_rational(a)?;
            let k = const_rational(b)?;
            if !k.is_integer() {
                return None;
            }
            x.pow(k.to_i64()?).ok()
        }
        _ => None,
    }
}

/// 判定一条约束在该赋值下是否成立。
/// 返回 None 表示区间无法确定符号——该点被保守地排除。
pub fn satisfies(c: &Constraint, env: &BTreeMap<String, Iv>) -> Option<bool> {
    let d = Expr::sub(c.lhs.clone(), c.rhs.clone());

    // 优先精确判定（能区分"恰好为零"与"区间跨零"）
    let renv: BTreeMap<String, Rational> = env
        .iter()
        .filter_map(|(k, v)| {
            // 仅当区间退化时才可能对应精确有理数
            if v.lo == v.hi {
                crate::interval::f64_to_rational(v.lo).map(|q| (k.clone(), q))
            } else {
                None
            }
        })
        .collect();
    if let Ok(q) = eval_exact(&d, &renv) {
        let sg = if q.is_zero() {
            0i8
        } else if q.is_neg() {
            -1
        } else {
            1
        };
        return Some(match c.rel {
            Rel::Eq => sg == 0,
            Rel::Ne => sg != 0,
            Rel::Lt => sg < 0,
            Rel::Le => sg <= 0,
            Rel::Gt => sg > 0,
            Rel::Ge => sg >= 0,
        });
    }

    let v = match eval_iv(&d, env) {
        Ok(v) => v,
        Err(_) => return Some(false),
    };
    match c.rel {
        Rel::Eq => match v.sign() {
            Some(0) => Some(true),
            Some(_) => Some(false),
            None => None,
        },
        Rel::Ne => match v.sign() {
            Some(0) => Some(false),
            Some(_) => Some(true),
            None => None,
        },
        Rel::Lt => match v.sign() {
            Some(-1) => Some(true),
            Some(_) => Some(false),
            None => None,
        },
        Rel::Le => match v.sign() {
            Some(-1) | Some(0) => Some(true),
            Some(_) => Some(false),
            None => None,
        },
        Rel::Gt => match v.sign() {
            Some(1) => Some(true),
            Some(_) => Some(false),
            None => None,
        },
        Rel::Ge => match v.sign() {
            Some(1) | Some(0) => Some(true),
            Some(_) => Some(false),
            None => None,
        },
    }
}

/// 反例搜索结果
#[derive(Clone, Debug)]
pub struct Found {
    pub assignment: Vec<(String, Rational)>,
    pub lhs: Iv,
    pub rhs: Iv,
    pub diff: Iv,
}

/// 候选点：先小整数，再常见分数。
fn candidate_values(sort: Sort) -> Vec<Rational> {
    let mut v = Vec::new();
    for k in 0..=9i64 {
        for s in [1i64, -1] {
            let n = k * s;
            let q = Rational::from_i64(n);
            if sort.contains_rational(&q) {
                v.push(q);
            }
        }
    }
    for (n, d) in [(1i64, 2i64), (1, 3), (2, 3), (3, 2), (1, 4), (3, 4), (1, 5)] {
        for s in [1i64, -1] {
            if let Ok(q) = Rational::new(BigInt::from_i64(n * s), BigInt::from_i64(d)) {
                if sort.contains_rational(&q) {
                    v.push(q);
                }
            }
        }
    }
    // 去重
    v.sort_by(|a, b| a.cmp_exact(b));
    v.dedup();
    v
}

/// 搜索反例。`diff` 是待检验"是否恒等于零"的表达式。
pub fn search_counterexample(
    claim: &Claim,
    ctx: &Ctx,
    diff: &Expr,
    max_points: usize,
) -> Result<Option<Found>, String> {
    // 收集自由变量
    let mut syms = BTreeMap::new();
    claim.lhs.free_symbols(&mut syms);
    claim.rhs.free_symbols(&mut syms);
    diff.free_symbols(&mut syms);
    for c in &claim.constraints {
        c.lhs.free_symbols(&mut syms);
        c.rhs.free_symbols(&mut syms);
    }
    let names: Vec<String> = syms
        .keys()
        .filter(|s| !matches!(s.as_str(), "pi" | "PI" | "Pi" | "e" | "E"))
        .cloned()
        .collect();

    if names.len() > 4 {
        return Err("变量数超过 4，反例搜索空间过大".into());
    }

    let cand: Vec<Vec<Rational>> = names
        .iter()
        .map(|n| candidate_values(ctx.sort_or_real(n)))
        .collect();

    let mut tried = 0usize;
    let mut idx = vec![0usize; names.len()];
    loop {
        if tried >= max_points {
            return Ok(None);
        }
        // 当前赋值
        let mut env: BTreeMap<String, Iv> = BTreeMap::new();
        let mut asg: Vec<(String, Rational)> = Vec::new();
        let mut ok_env = true;
        for (i, n) in names.iter().enumerate() {
            let q = &cand[i][idx[i]];
            match rational_to_iv(q) {
                Some(iv) => {
                    env.insert(n.clone(), iv);
                    asg.push((n.clone(), q.clone()));
                }
                None => {
                    ok_env = false;
                    break;
                }
            }
        }
        if ok_env {
            tried += 1;
            // 约束必须全部满足
            let mut sat = true;
            for c in &claim.constraints {
                match satisfies(c, &env) {
                    Some(true) => {}
                    _ => {
                        sat = false;
                        break;
                    }
                }
            }
            if sat {
                // 先精确求值，再退回区间
                let renv: BTreeMap<String, Rational> = asg.iter().cloned().collect();
                if let (Ok(lq), Ok(rq)) = (
                    eval_exact(&claim.lhs, &renv),
                    eval_exact(&claim.rhs, &renv),
                ) {
                    if lq != rq {
                        let lv = rational_to_iv(&lq).unwrap_or(Iv::zero());
                        let rv = rational_to_iv(&rq).unwrap_or(Iv::zero());
                        return Ok(Some(Found {
                            assignment: asg,
                            lhs: lv,
                            rhs: rv,
                            diff: lv.sub(&rv),
                        }));
                    }
                    continue;
                }

                let l = eval_iv(&claim.lhs, &env);
                let r = eval_iv(&claim.rhs, &env);
                match (l, r) {
                    (Ok(lv), Ok(rv)) => {
                        let dv = lv.sub(&rv);
                        // 严格非零才算反例
                        if let Some(s) = dv.sign() {
                            if s != 0 {
                                return Ok(Some(Found {
                                    assignment: asg,
                                    lhs: lv,
                                    rhs: rv,
                                    diff: dv,
                                }));
                            }
                        }
                    }
                    // 定义域外或无法求值：不是反例，继续下一个点
                    _ => {}
                }
            }
        }

        // 递增索引（混合进制）
        let mut i = 0;
        loop {
            if i == names.len() {
                return Ok(None);
            }
            idx[i] += 1;
            if idx[i] < cand[i].len() {
                break;
            }
            idx[i] = 0;
            i += 1;
        }
    }
}

/// 通用违反搜索：寻找一个使 `claim` 不成立的赋值。
///
/// 精确求值优先（符号完全确定），失败时退回严格区间（仅当区间不含零边界时判定）。
pub fn search_violation(
    claim: &Claim,
    ctx: &Ctx,
    max_points: usize,
) -> Result<Option<Found>, String> {
    let mut syms = BTreeMap::new();
    claim.lhs.free_symbols(&mut syms);
    claim.rhs.free_symbols(&mut syms);
    for c in &claim.constraints {
        c.lhs.free_symbols(&mut syms);
        c.rhs.free_symbols(&mut syms);
    }
    let names: Vec<String> = syms
        .keys()
        .filter(|s| !matches!(s.as_str(), "pi" | "PI" | "Pi" | "e" | "E"))
        .cloned()
        .collect();
    if names.len() > 4 {
        return Err("变量数超过 4，反例搜索空间过大".into());
    }
    let cand: Vec<Vec<Rational>> = names
        .iter()
        .map(|n| candidate_values(ctx.sort_or_real(n)))
        .collect();
    let diff = Expr::sub(claim.lhs.clone(), claim.rhs.clone());

    let mut tried = 0usize;
    let mut idx = vec![0usize; names.len()];
    loop {
        if tried >= max_points {
            return Ok(None);
        }
        let mut env: BTreeMap<String, Iv> = BTreeMap::new();
        let mut renv: BTreeMap<String, Rational> = BTreeMap::new();
        let mut asg: Vec<(String, Rational)> = Vec::new();
        let mut ok_env = true;
        for (i, n) in names.iter().enumerate() {
            let q = cand[i][idx[i]].clone();
            match rational_to_iv(&q) {
                Some(iv) => {
                    env.insert(n.clone(), iv);
                    renv.insert(n.clone(), q.clone());
                    asg.push((n.clone(), q));
                }
                None => {
                    ok_env = false;
                    break;
                }
            }
        }
        if ok_env {
            tried += 1;
            let mut sat = true;
            for c in &claim.constraints {
                if satisfies(c, &env) != Some(true) {
                    sat = false;
                    break;
                }
            }
            if sat {
                // 路径一：精确有理求值
                if let Ok(q) = eval_exact(&diff, &renv) {
                    let sgn: i8 = if q.is_zero() {
                        0
                    } else if q.is_neg() {
                        -1
                    } else {
                        1
                    };
                    let violated = match claim.rel {
                        Rel::Eq => sgn != 0,
                        Rel::Ne => sgn == 0,
                        Rel::Lt => sgn >= 0,
                        Rel::Le => sgn > 0,
                        Rel::Gt => sgn <= 0,
                        Rel::Ge => sgn < 0,
                    };
                    if violated {
                        let lv = rational_to_iv(&eval_exact(&claim.lhs, &renv).unwrap_or_else(|_| q.clone()))
                            .unwrap_or(Iv::zero());
                        let rv = rational_to_iv(&eval_exact(&claim.rhs, &renv).unwrap_or_else(|_| q.clone()))
                            .unwrap_or(Iv::zero());
                        return Ok(Some(Found {
                            assignment: asg,
                            lhs: lv,
                            rhs: rv,
                            diff: Iv::exact(if sgn == 0 { 0.0 } else { sgn as f64 }),
                        }));
                    }
                    continue;
                }

                // 路径二：严格区间
                if let (Ok(lv), Ok(rv)) = (eval_iv(&claim.lhs, &env), eval_iv(&claim.rhs, &env)) {
                    let dv = lv.sub(&rv);
                    let violated = match claim.rel {
                        Rel::Eq => matches!(dv.sign(), Some(1) | Some(-1)),
                        Rel::Ne => dv.lo == 0.0 && dv.hi == 0.0,
                        Rel::Lt => dv.lo >= 0.0,
                        Rel::Le => dv.lo > 0.0,
                        Rel::Gt => dv.hi <= 0.0,
                        Rel::Ge => dv.hi < 0.0,
                    };
                    if violated {
                        return Ok(Some(Found {
                            assignment: asg,
                            lhs: lv,
                            rhs: rv,
                            diff: dv,
                        }));
                    }
                }
            }
        }
        let mut i = 0;
        loop {
            if i == names.len() {
                return Ok(None);
            }
            idx[i] += 1;
            if idx[i] < cand[i].len() {
                break;
            }
            idx[i] = 0;
            i += 1;
        }
    }
}

/// 自适应反例搜索 —— 区间分支定界（Branch & Bound）。
///
/// 与 `search_counterexample`（固定网格）不同，本函数用严格区间算术计算
/// `f = lhs - rhs` 在子区间上的界，并**根据区间符号做出决策**：
///   - 区间严格不含 0 且符号与命题冲突 → 立即在该区间内取一点作为反例；
///   - 区间跨零 → 优先细分（对半），收敛到某个确定符号的子区间后停止；
///   - 用"区间宽度 × |f|上界"优先级队列，优先探索最有希望找到反例的区域。
///
/// 这仍是**可靠性优先**：只报告"严格可证"的反例，找不到绝不等于成立。
pub fn search_counterexample_adaptive(
    claim: &Claim,
    ctx: &Ctx,
    max_iters: usize,
) -> Result<Option<Found>, String> {
    let mut syms = BTreeMap::new();
    claim.lhs.free_symbols(&mut syms);
    claim.rhs.free_symbols(&mut syms);
    for c in &claim.constraints {
        c.lhs.free_symbols(&mut syms);
        c.rhs.free_symbols(&mut syms);
    }
    let names: Vec<String> = syms
        .keys()
        .filter(|s| !matches!(s.as_str(), "pi" | "PI" | "Pi" | "e" | "E"))
        .cloned()
        .collect();
    if names.is_empty() {
        return Ok(None); // 无量，直接交给常量判定
    }
    if names.len() > 4 {
        return Err("变量数超过 4，反例搜索空间过大".into());
    }
    let diff = Expr::sub(claim.lhs.clone(), claim.rhs.clone());

    // 搜索只覆盖有限的初始盒；找不到反例仍然不能推出命题成立。
    // 简单变量-常量约束会把初始盒移到约束边界附近，避免固定 [-16,16]
    // 永远够不到 x > 1000 这类显式限定的可行区。其他复杂约束仍由后续
    // 区间剪枝与精确采样处理。Nat 变量从 0 开始。
    let seed: Vec<Iv> = names
        .iter()
        .map(|n| {
            let so = ctx.sort_or_real(n);
            let (l, h) = match so {
                crate::ast::Sort::Nat => (0.0, 16.0),
                crate::ast::Sort::Int | crate::ast::Sort::Real => (-16.0, 16.0),
            };
            constraint_seed(n, so, &claim.constraints, Iv::new(l, h))
        })
        .collect();

    // 简单优先队列：用 Vec 每次取最大"得分"的盒子
    let mut queue: Vec<(f64, usize, Vec<Iv>)> = Vec::new();
    let score = box_score(&diff, &names, &seed);
    queue.push((score, 0usize, seed));

    let mut iteration = 0usize;
    while let Some((_, depth, bx)) = pop_max(&mut queue) {
        if iteration >= max_iters || depth > 60 {
            return Ok(None);
        }
        iteration += 1;

        // 若整数/自然数变量所在盒子没有任何可取整数点，则可安全剪枝。
        if !box_has_sort_point(ctx, &names, &bx) {
            continue;
        }

        // 仅当区间证明约束在整个盒子上都不成立时剪枝。定义域边界
        // （例如 1/x 在跨过 0 的盒子上）不能被当作整个盒子不可行。
        let env: BTreeMap<String, Iv> = names
            .iter()
            .cloned()
            .zip(bx.iter().copied())
            .collect();
        if !constraints_possible(claim, &env)? {
            continue;
        }

        // 尝试在盒内构造一个精确赋值。整数变量只会取整数，且约束、
        // 定义域和原命题都会在该赋值上再次检查。
        if let Some(found) = sample_midpoint(claim, ctx, &names, &bx) {
            return Ok(Some(found));
        }

        // 盒子整体满足命题时无需继续细分；其余情况要继续缩小，不能
        // 因为区间跨越定义域边界就直接丢弃整个盒子。
        match eval_iv(&diff, &env) {
            Ok(fiv) if relation_all_holds(claim.rel, &fiv) => continue,
            Ok(_) => {}
            Err(EvalErr::DomainViolation(_)) => {}
            Err(EvalErr::Unsupported(msg)) => {
                return Err(format!("自适应反例搜索不支持该表达式：{}", msg));
            }
            Err(EvalErr::Unbound(name)) => {
                return Err(format!("自适应反例搜索变量未绑定：{}", name));
            }
        }

        if iteration >= max_iters {
            return Ok(None);
        }

        // 跨零、定义域不确定或无法在当前样本证实的盒子都细分。
        if let Some(widest) = widest_splittable_dim(&bx, ctx, &names) {
            let (left, right) = split_box(&bx, widest);
            let s_l = box_score(&diff, &names, &left);
            let s_r = box_score(&diff, &names, &right);
            queue.push((s_l, depth + 1, left));
            queue.push((s_r, depth + 1, right));
        }
    }
    Ok(None)
}

/// 用直接的一元常量不等式调整有限搜索盒。边界使用有理数的外包区间，
/// 因此不会把真实可行点排除；每次命中边界后额外留出一小段采样空间。
/// 这只是搜索启发式，未覆盖的区域仍然可能含有反例。
fn constraint_seed(name: &str, sort: Sort, constraints: &[Constraint], mut seed: Iv) -> Iv {
    for c in constraints {
        let (rel, bound) = if matches!(&c.lhs, Expr::Sym(s) if s == name) {
            (c.rel, const_rational(&c.rhs))
        } else if matches!(&c.rhs, Expr::Sym(s) if s == name) {
            (c.rel.flip(), const_rational(&c.lhs))
        } else {
            continue;
        };
        let Some(bound) = bound else { continue };
        let Some(biv) = rational_to_iv(&bound) else { continue };
        if !biv.is_finite() || biv.lo.abs().max(biv.hi.abs()) > 1.0e12 {
            continue;
        }
        let center = biv.lo / 2.0 + biv.hi / 2.0;
        let margin = (center.abs() * 0.05).max(1.0);
        match rel {
            Rel::Gt | Rel::Ge => {
                seed.lo = seed.lo.max(biv.lo);
                let hi = biv.hi + margin;
                if hi.is_finite() { seed.hi = seed.hi.max(hi); }
            }
            Rel::Lt | Rel::Le => {
                seed.hi = seed.hi.min(biv.hi);
                let lo = biv.lo - margin;
                if lo.is_finite() { seed.lo = seed.lo.min(lo); }
            }
            // 等式和不等式边界需要精确候选值，不能通过浮点盒子近似缩窄。
            Rel::Eq | Rel::Ne => {}
        }
    }

    // 交叉约束可能形成空盒；保持它为空，让后续按类型点数检查安全剪枝。
    // 对 Nat 再施加自然的非负下界。
    if sort == Sort::Nat {
        seed.lo = seed.lo.max(0.0);
    }
    seed
}

/// 判断约束是否还有可能在区间盒中成立。求值遇到定义域边界时保留盒子
/// 供后续细分；只有严格证明整个区间不满足约束才返回 false。
fn constraints_possible(claim: &Claim, env: &BTreeMap<String, Iv>) -> Result<bool, String> {
    for c in &claim.constraints {
        let diff = Expr::sub(c.lhs.clone(), c.rhs.clone());
        match eval_iv(&diff, env) {
            Ok(v) if !relation_possible(c.rel, &v) => return Ok(false),
            Ok(_) | Err(EvalErr::DomainViolation(_)) => {}
            Err(EvalErr::Unsupported(msg)) => {
                return Err(format!("约束区间求值不支持：{}", msg));
            }
            Err(EvalErr::Unbound(name)) => {
                return Err(format!("约束变量未绑定：{}", name));
            }
        }
    }
    Ok(true)
}

fn relation_possible(rel: Rel, v: &Iv) -> bool {
    match rel {
        Rel::Eq => v.contains_zero(),
        Rel::Ne => !(v.lo == 0.0 && v.hi == 0.0),
        Rel::Lt => v.lo < 0.0,
        Rel::Le => v.lo <= 0.0,
        Rel::Gt => v.hi > 0.0,
        Rel::Ge => v.hi >= 0.0,
    }
}

/// 整个区间盒都满足关系时返回 true；其他情况都需要尝试取样或细分。
fn relation_all_holds(rel: Rel, v: &Iv) -> bool {
    match rel {
        Rel::Eq => v.lo == 0.0 && v.hi == 0.0,
        Rel::Ne => matches!(v.sign(), Some(1) | Some(-1)),
        Rel::Lt => v.hi < 0.0,
        Rel::Le => v.hi <= 0.0,
        Rel::Gt => v.lo > 0.0,
        Rel::Ge => v.lo >= 0.0,
    }
}

fn box_has_sort_point(ctx: &Ctx, names: &[String], bx: &[Iv]) -> bool {
    names.iter().enumerate().all(|(i, n)| match ctx.sort_or_real(n) {
        Sort::Real => true,
        Sort::Int => bx[i].lo.ceil() <= bx[i].hi.floor(),
        Sort::Nat => bx[i].lo.ceil().max(0.0) <= bx[i].hi.floor(),
    })
}

fn widest_splittable_dim(bx: &[Iv], ctx: &Ctx, names: &[String]) -> Option<usize> {
    bx.iter()
        .enumerate()
        .filter(|(i, v)| {
            if !v.lo.is_finite() || !v.hi.is_finite() || v.lo >= v.hi {
                return false;
            }
            let mid = v.lo / 2.0 + v.hi / 2.0;
            if mid <= v.lo || mid >= v.hi {
                return false;
            }
            match ctx.sort_or_real(&names[*i]) {
                Sort::Real => true,
                Sort::Int => v.lo.ceil() < v.hi.floor(),
                Sort::Nat => v.lo.ceil().max(0.0) < v.hi.floor(),
            }
        })
        .max_by(|(_, a), (_, b)| a.width().total_cmp(&b.width()))
        .map(|(i, _)| i)
}

/// 判断区间是否构成严格违反
fn violates_interval(rel: &Rel, fiv: &Iv) -> bool {
    match rel {
        Rel::Eq => matches!(fiv.sign(), Some(1) | Some(-1)),
        Rel::Ne => fiv.lo == 0.0 && fiv.hi == 0.0,
        Rel::Lt => fiv.lo >= 0.0,
        Rel::Le => fiv.lo > 0.0,
        Rel::Gt => fiv.hi <= 0.0,
        Rel::Ge => fiv.hi < 0.0,
    }
}

/// 盒子得分：|f|上界 × 宽度（越大越值得探索）
fn box_score(diff: &Expr, names: &[String], bx: &[Iv]) -> f64 {
    let env: BTreeMap<String, Iv> = names.iter().cloned().zip(bx.iter().copied()).collect();
    match eval_iv(diff, &env) {
        Ok(fiv) => {
            let mag = fiv.lo.abs().max(fiv.hi.abs());
            let width: f64 = bx.iter().map(|b| b.width()).sum();
            mag * (1.0 + width)
        }
        Err(_) => 0.0,
    }
}

fn pop_max(queue: &mut Vec<(f64, usize, Vec<Iv>)>) -> Option<(f64, usize, Vec<Iv>)> {
    if queue.is_empty() {
        return None;
    }
    let mut best = 0usize;
    for i in 1..queue.len() {
        if queue[i].0 > queue[best].0 {
            best = i;
        }
    }
    Some(queue.swap_remove(best))
}

fn split_box(bx: &[Iv], dim: usize) -> (Vec<Iv>, Vec<Iv>) {
    let mut l = bx.to_vec();
    let mut r = bx.to_vec();
    let mid = bx[dim].lo / 2.0 + bx[dim].hi / 2.0;
    l[dim] = Iv::new(bx[dim].lo, mid);
    r[dim] = Iv::new(mid, bx[dim].hi);
    (l, r)
}

/// 在盒子的中点取样，构造一个精确/区间反例
fn sample_midpoint(
    claim: &Claim,
    ctx: &Ctx,
    names: &[String],
    bx: &[Iv],
) -> Option<Found> {
    let mut asg: Vec<(String, Rational)> = Vec::new();
    for (i, n) in names.iter().enumerate() {
        let mid = bx[i].lo / 2.0 + bx[i].hi / 2.0;
        let q = match ctx.sort_or_real(n) {
            Sort::Real => crate::interval::f64_to_rational(mid)?,
            Sort::Int | Sort::Nat => {
                let lower = if ctx.sort_or_real(n) == Sort::Nat {
                    bx[i].lo.ceil().max(0.0)
                } else {
                    bx[i].lo.ceil()
                };
                let upper = bx[i].hi.floor();
                if lower > upper || lower < i64::MIN as f64 || upper > i64::MAX as f64 {
                    return None;
                }
                Rational::from_i64((mid.round().clamp(lower, upper)) as i64)
            }
        };
        asg.push((n.clone(), q));
    }
    let renv: BTreeMap<String, Rational> = asg.iter().cloned().collect();
    let env: BTreeMap<String, Iv> = asg
        .iter()
        .filter_map(|(n, q)| rational_to_iv(q).map(|iv| (n.clone(), iv)))
        .collect();
    if env.len() != asg.len() {
        return None;
    }

    // 条件必须在精确赋值处成立。超越条件只接受区间能严格确认的情况。
    for c in &claim.constraints {
        let d = Expr::sub(c.lhs.clone(), c.rhs.clone());
        match eval_exact(&d, &renv) {
            Ok(q) if relation_holds_exact(c.rel, &q) => {}
            Ok(_) => return None,
            Err(_) => {
                let v = eval_iv(&d, &env).ok()?;
                if !relation_all_holds(c.rel, &v) {
                    return None;
                }
            }
        }
    }

    let (lhs, rhs) = match (eval_exact(&claim.lhs, &renv), eval_exact(&claim.rhs, &renv)) {
        (Ok(lq), Ok(rq)) => {
            let dv = &lq - &rq;
            if relation_holds_exact(claim.rel, &dv) {
                return None;
            }
            (rational_to_iv(&lq)?, rational_to_iv(&rq)?)
        }
        _ => {
            let lv = eval_iv(&claim.lhs, &env).ok()?;
            let rv = eval_iv(&claim.rhs, &env).ok()?;
            let dv = lv.sub(&rv);
            if !violates_interval(&claim.rel, &dv) {
                return None;
            }
            (lv, rv)
        }
    };
    let diff = lhs.sub(&rhs);
    Some(Found { assignment: asg, lhs, rhs, diff })
}

fn relation_holds_exact(rel: Rel, d: &Rational) -> bool {
    match rel {
        Rel::Eq => d.is_zero(),
        Rel::Ne => !d.is_zero(),
        Rel::Lt => d.is_neg(),
        Rel::Le => d.is_neg() || d.is_zero(),
        Rel::Gt => d.is_pos(),
        Rel::Ge => d.is_pos() || d.is_zero(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn env(pairs: &[(&str, i64)]) -> BTreeMap<String, Iv> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), Iv::exact(*v as f64)))
            .collect()
    }

    fn lhs(s: &str) -> Expr {
        parse(&format!("{} = 0", s)).unwrap().claim.lhs
    }

    #[test]
    fn eval_basic() {
        let e = lhs("x + 1");
        let v = eval_iv(&e, &env(&[("x", 2)])).unwrap();
        assert!(v.lo <= 3.0 && v.hi >= 3.0);
    }

    #[test]
    fn eval_div_by_zero_is_domain_violation() {
        let e = lhs("1/x");
        let r = eval_iv(&e, &env(&[("x", 0)]));
        assert!(matches!(r, Err(EvalErr::DomainViolation(_))));
    }

    #[test]
    fn eval_ln_negative_violation() {
        let e = lhs("ln(x)");
        assert!(matches!(
            eval_iv(&e, &env(&[("x", -1)])),
            Err(EvalErr::DomainViolation(_))
        ));
    }

    #[test]
    fn eval_sqrt_negative_violation() {
        let e = lhs("sqrt(x)");
        assert!(matches!(
            eval_iv(&e, &env(&[("x", -4)])),
            Err(EvalErr::DomainViolation(_))
        ));
    }

    #[test]
    fn eval_unbound() {
        let e = lhs("y");
        assert!(matches!(eval_iv(&e, &env(&[])), Err(EvalErr::Unbound(_))));
    }

    #[test]
    fn constraint_satisfaction() {
        let p = parse("x = x where x != 1").unwrap();
        let c = &p.claim.constraints[0];
        assert_eq!(satisfies(c, &env(&[("x", 2)])), Some(true));
        // 精确有理路径应能区分"恰好为零"
        assert_eq!(satisfies(c, &env(&[("x", 1)])), Some(false));
        assert_eq!(satisfies(c, &env(&[("x", 0)])), Some(true));
    }

    #[test]
    fn find_counterexample_simple() {
        // x^2 = x 的反例：x=2
        let p = parse("x^2 = x").unwrap();
        let diff = Expr::sub(p.claim.lhs.clone(), p.claim.rhs.clone());
        let f = search_counterexample(&p.claim, &p.ctx, &diff, 500).unwrap();
        assert!(f.is_some());
        let f = f.unwrap();
        assert!(f.diff.sign().unwrap() != 0);
    }

    #[test]
    fn no_counterexample_for_identity() {
        // 恒等式不应找到反例
        let p = parse("x^2 - 1 = (x-1)*(x+1)").unwrap();
        let diff = Expr::sub(p.claim.lhs.clone(), p.claim.rhs.clone());
        let f = search_counterexample(&p.claim, &p.ctx, &diff, 300).unwrap();
        assert!(f.is_none());
    }

    #[test]
    fn counterexample_respects_domain() {
        // 1/x = 1/x 的差恒为 0；x=0 越界，不能当反例
        let p = parse("1/x = 1/x").unwrap();
        let diff = Expr::sub(p.claim.lhs.clone(), p.claim.rhs.clone());
        let f = search_counterexample(&p.claim, &p.ctx, &diff, 300).unwrap();
        assert!(f.is_none());
    }

    #[test]
    fn counterexample_respects_constraints() {
        // x^2 = x 在 x>1 约束下仍应找到反例（x=2）
        let p = parse("x^2 = x where x > 1").unwrap();
        let diff = Expr::sub(p.claim.lhs.clone(), p.claim.rhs.clone());
        let f = search_counterexample(&p.claim, &p.ctx, &diff, 500).unwrap().unwrap();
        let x = f.assignment.iter().find(|(k, _)| k == "x").unwrap();
        assert!(x.1 > Rational::from_i64(1));
    }

    #[test]
    fn constraint_blocks_all_points() {
        // 约束与候选点冲突时不应给出反例
        let p = parse("x^2 = x where x > 1000").unwrap();
        let diff = Expr::sub(p.claim.lhs.clone(), p.claim.rhs.clone());
        let f = search_counterexample(&p.claim, &p.ctx, &diff, 300).unwrap();
        assert!(f.is_none());
    }

    #[test]
    fn transcendentals_evaluable() {
        let e = lhs("sin(x)^2 + cos(x)^2");
        let v = eval_iv(&e, &env(&[("x", 1)])).unwrap();
        assert!(v.lo <= 1.0 && v.hi >= 1.0);
        assert!(v.width() < 1e-9);
    }

    #[test]
    fn adaptive_finds_counterexample() {
        // x^2 = x 的反例（x=2 或分数）
        let p = parse("x^2 = x").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 2000).unwrap();
        assert!(f.is_some());
        let f = f.unwrap();
        assert!(f.diff.sign().unwrap() != 0);
    }

    #[test]
    fn adaptive_no_counterexample_for_identity() {
        let p = parse("x^2 - 1 = (x-1)*(x+1)").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 2000).unwrap();
        assert!(f.is_none());
    }

    #[test]
    fn adaptive_respects_domain() {
        // 1/x = 2/x 在所有合法 x 上都是假命题；跨过 x=0 的盒子必须细分，
        // 不能因为其中一部分超出定义域而整体丢掉。
        let p = parse("1/x = 2/x").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 3000).unwrap();
        let f = f.expect("应在合法定义域中找到严格反例");
        for (k, v) in &f.assignment {
            assert!(!v.is_zero(), "变量 {} 不应取 0（定义域外）", k);
        }
    }

    #[test]
    fn adaptive_never_uses_fractional_integer_witness() {
        // 连续区间 (0,1) 含有 x^2 > 1 的反例，但其中没有整数。
        // Int 变量不得用分数采样伪造反例。
        let p = parse("var n : Int n^2 > 1 where n > 0, n < 1").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 3000).unwrap();
        assert!(f.is_none(), "没有合法整数赋值时不能报告反例");
    }

    #[test]
    fn adaptive_integer_witness_is_integral() {
        let p = parse("var n : Int n^2 = 2").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 3000)
            .unwrap()
            .expect("应找到整数反例");
        let n = f.assignment.iter().find(|(name, _)| name == "n").unwrap();
        assert!(n.1.is_integer(), "整数变量反例必须是整数：{}", n.1);
    }

    #[test]
    fn adaptive_natural_witness_is_nonnegative_integer() {
        let p = parse("var n : Nat n^2 = 2").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 3000)
            .unwrap()
            .expect("应找到自然数反例");
        let n = f.assignment.iter().find(|(name, _)| name == "n").unwrap();
        assert!(n.1.is_integer(), "自然数变量反例必须是整数：{}", n.1);
        assert!(!n.1.is_neg(), "自然数变量反例不能为负：{}", n.1);
    }

    #[test]
    fn adaptive_finds_inequality_violation() {
        // x^2 < 0 是假命题（x² 恒非负），应能找到反例（如 x=0 使 x²=0 不满足 <0）
        let p = parse("x^2 < 0").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 2000).unwrap();
        assert!(f.is_some(), "x^2 < 0 是假命题，应能找到反例");
        // 而 x^2 >= 0 是真命题，不应找到反例
        let p2 = parse("x^2 >= 0").unwrap();
        let f2 = search_counterexample_adaptive(&p2.claim, &p2.ctx, 2000).unwrap();
        assert!(f2.is_none(), "x^2 >= 0 恒真，不应有反例");
    }

    #[test]
    fn adaptive_seeds_box_from_large_positive_constraint() {
        // 固定 [-16, 16] 会完全错过这个可行域；约束引导应把有限搜索盒
        // 移到边界附近，并仍然通过精确赋值检查后才返回反例。
        let p = parse("x^2 = x where x > 1000").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 100).unwrap()
            .expect("应找到约束边界附近的反例");
        let x = &f.assignment.iter().find(|(k, _)| k == "x").unwrap().1;
        assert!(*x > Rational::from_i64(1000));
    }

    #[test]
    fn adaptive_seeds_box_from_reversed_negative_constraint() {
        // 变量位于右侧时必须反转关系并把盒子移向负侧。
        let p = parse("x^2 = x where -1000 > x").unwrap();
        let f = search_counterexample_adaptive(&p.claim, &p.ctx, 100).unwrap()
            .expect("应找到负侧约束边界附近的反例");
        let x = &f.assignment.iter().find(|(k, _)| k == "x").unwrap().1;
        assert!(*x < Rational::from_i64(-1000));
    }
}
