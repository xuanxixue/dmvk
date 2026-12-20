//! 数论与组合数学（精确整数）。
//!
//! 科研用途：密码学参数验证、组合计数、离散结构分析、模运算推导。
//! 素性测试对 < 3.3×10²⁴ 的整数是确定性的（固定基集），
//! 更大整数退化为强概率测试——返回结果中如实标注。

use crate::bigint::BigInt;
use crate::rational::Rational;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq)]
pub struct Primality {
    pub is_prime: bool,
    /// 是否确定性（否则为强概率测试）
    pub deterministic: bool,
}

/// 小素数表（试除用）
const SMALL: &[i64] = &[
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
];

/// Miller-Rabin 固定基集：对 n < 3.3×10²⁴ 确定性
const BASES: &[i64] = &[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];

/// 模幂 a^e mod m，快速幂
pub fn mod_pow(a: &BigInt, e: &BigInt, m: &BigInt) -> BigInt {
    let mut e = e.clone();
    if m.is_one() {
        return BigInt::zero();
    }
    let mut base = a % m;
    if base.is_neg() {
        base = &base + m;
    }
    let mut acc = BigInt::one();
    while !e.is_zero() {
        if e.mag.first().map(|x| x & 1 == 1).unwrap_or(false) {
            acc = &(&acc * &base) % m;
        }
        base = &(&base * &base) % m;
        // e >>= 1
        div2(&mut e);
    }
    acc
}

fn div2(x: &mut BigInt) {
    let mut carry = 0u32;
    for l in x.mag.iter_mut().rev() {
        let v = ((carry as u64) << 32) | (*l as u64);
        *l = (v >> 1) as u32;
        carry = (v & 1) as u32;
    }
    while x.mag.last() == Some(&0) {
        x.mag.pop();
    }
    if x.mag.is_empty() {
        x.neg = false;
    }
}

pub fn is_prime(n: &BigInt) -> Primality {
    if n.is_neg() || n.to_i64().map(|v| v < 2).unwrap_or(false) {
        return Primality { is_prime: false, deterministic: true };
    }
    for &p in SMALL {
        if let Some(v) = n.to_i64() {
            if v == p {
                return Primality { is_prime: true, deterministic: true };
            }
        }
        if (n % &BigInt::from_i64(p)).is_zero() {
            return Primality { is_prime: false, deterministic: true };
        }
    }

    // 写 n-1 = d * 2^s
    let one = BigInt::one();
    let mut d = n - &one;
    let mut s = 0u32;
    while !d.is_zero() && d.mag[0] & 1 == 0 {
        div2(&mut d);
        s += 1;
    }
    if d.is_zero() {
        return Primality { is_prime: false, deterministic: true };
    }

    for &a in BASES {
        let ab = BigInt::from_i64(a);
        if &ab >= n {
            continue;
        }
        let mut x = mod_pow(&ab, &d, n);
        if x.is_one() || &x == &(n - &one) {
            continue;
        }
        let mut witness = true;
        for _ in 1..s {
            x = &(&x * &x) % n;
            if &x == &(n - &one) {
                witness = false;
                break;
            }
        }
        if witness {
            return Primality { is_prime: false, deterministic: true };
        }
    }

    // 基集对 < 3.3e24 确定性；更大的数只作概率判断
    let det = n.bits() < 82;
    Primality { is_prime: true, deterministic: det }
}

/// 试除分解（对中小整数足够；返回素因子升序）
pub fn factorize(n: &BigInt) -> Result<Vec<BigInt>, String> {
    if n.is_neg() || n.is_zero() {
        return Err("分解要求正整数".into());
    }
    if n.is_one() {
        return Ok(vec![]);
    }
    let mut rest = n.clone();
    let mut out = Vec::new();
    for &p in SMALL {
        let pb = BigInt::from_i64(p);
        while (&rest % &pb).is_zero() {
            out.push(pb.clone());
            rest = &rest / &pb;
        }
        if rest.is_one() {
            return Ok(out);
        }
    }
    // 奇数试除（上限 200000，避免长时间运行）
    let mut d = 101i64;
    while d < 200_000 && (BigInt::from_i64(d) * BigInt::from_i64(d)) <= rest {
        let db = BigInt::from_i64(d);
        while (&rest % &db).is_zero() {
            out.push(db.clone());
            rest = &rest / &db;
        }
        d += 2;
    }
    if !rest.is_one() {
        out.push(rest);
    }
    Ok(out)
}

/// 欧拉 φ(n)
pub fn totient(n: &BigInt) -> Result<BigInt, String> {
    if n.is_neg() || n.is_zero() {
        return Err("φ(n) 要求正整数".into());
    }
    if n.is_one() {
        return Ok(BigInt::one());
    }
    let fs = factorize(n)?;
    let mut result = n.clone();
    let mut seen: Vec<BigInt> = Vec::new();
    for p in fs {
        if seen.contains(&p) {
            continue;
        }
        seen.push(p.clone());
        result = &result / &p * &(p - BigInt::one());
    }
    Ok(result)
}

/// 模逆元：a^(-1) mod m
pub fn mod_inv(a: &BigInt, m: &BigInt) -> Result<BigInt, String> {
    if m.is_zero() {
        return Err("模数不能为零".into());
    }
    let g = a.gcd(m);
    if !g.is_one() {
        return Err(format!("{} 与 {} 不互素，模逆不存在", a, m));
    }
    // 扩展欧几里得
    let (mut old_r, mut r) = (a.clone(), m.clone());
    let (mut old_s, mut s) = (BigInt::one(), BigInt::zero());
    while !r.is_zero() {
        let q = &old_r / &r;
        let t = &old_r - &(&q * &r);
        old_r = r;
        r = t;
        let t2 = &old_s - &(&q * &s);
        old_s = s;
        s = t2;
    }
    let mut inv = old_s % m;
    if inv.is_neg() {
        inv = &inv + m;
    }
    Ok(inv)
}

/// 阶乘
pub fn factorial(n: usize) -> Result<BigInt, String> {
    if n > 10000 {
        return Err("阶乘参数超过 10000".into());
    }
    let mut acc = BigInt::one();
    for i in 2..=n {
        acc = &acc * &BigInt::from_i64(i as i64);
    }
    Ok(acc)
}

/// 二项式系数 C(n,k)
pub fn binomial(n: usize, k: usize) -> Result<BigInt, String> {
    if k > n {
        return Ok(BigInt::zero());
    }
    let k = k.min(n - k);
    let mut acc = BigInt::one();
    for i in 0..k {
        let num = BigInt::from_i64((n - i) as i64);
        let den = BigInt::from_i64((i + 1) as i64);
        acc = &(&acc * &num) / &den;
    }
    Ok(acc)
}

/// 排列数 P(n,k)
pub fn permutation(n: usize, k: usize) -> Result<BigInt, String> {
    if k > n {
        return Ok(BigInt::zero());
    }
    let mut acc = BigInt::one();
    for i in 0..k {
        acc = &acc * &BigInt::from_i64((n - i) as i64);
    }
    Ok(acc)
}

/// 数论函数汇总（便于 MCP 返回）
pub fn number_theory_report(n: &BigInt) -> Result<BTreeMap<String, String>, String> {
    let p = is_prime(n);
    let mut out = BTreeMap::new();
    out.insert("n".into(), n.to_string());
    out.insert("prime".into(), p.is_prime.to_string());
    out.insert("deterministic".into(), p.deterministic.to_string());
    if !n.is_zero() {
        let fs = factorize(n)?;
        out.insert("factors".into(), fs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" * "));
        if let Ok(phi) = totient(n) {
            out.insert("phi".into(), phi.to_string());
        }
    }
    Ok(out)
}

/// 有理数形式的分式化简（科研展示用）
pub fn as_reduced(q: &Rational) -> String {
    q.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(v: i64) -> BigInt {
        BigInt::from_i64(v)
    }

    #[test]
    fn mod_pow_correct() {
        // 3^13 mod 17 = 12；3^16 mod 17 = 1（费马小定理）
        assert_eq!(mod_pow(&b(3), &b(13), &b(17)), b(12));
        assert_eq!(mod_pow(&b(3), &b(16), &b(17)), b(1));
        // 2^10 mod 1000 = 24
        assert_eq!(mod_pow(&b(2), &b(10), &b(1000)), b(24));
    }

    #[test]
    fn primality_small() {
        for v in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 97, 101] {
            assert!(is_prime(&b(v)).is_prime, "{} 应为素数", v);
        }
        for v in [0, 1, 4, 9, 15, 21, 100] {
            assert!(!is_prime(&b(v)).is_prime, "{} 不应为素数", v);
        }
    }

    #[test]
    fn primality_large() {
        // 2^61 - 1 是梅森素数
        let m = b(2).pow(61) - b(1);
        assert!(is_prime(&m).is_prime);
        assert!(is_prime(&m).deterministic);
    }

    #[test]
    fn factorize_basic() {
        assert_eq!(factorize(&b(360)).unwrap(),
            vec![b(2), b(2), b(2), b(3), b(3), b(5)]);
    }

    #[test]
    fn totient_basic() {
        assert_eq!(totient(&b(12)).unwrap(), b(4));
        assert_eq!(totient(&b(7)).unwrap(), b(6));
    }

    #[test]
    fn mod_inv_basic() {
        assert_eq!(mod_inv(&b(3), &b(11)).unwrap(), b(4));
        assert!(mod_inv(&b(2), &b(4)).is_err());
    }

    #[test]
    fn factorial_binomial() {
        assert_eq!(factorial(5).unwrap(), b(120));
        assert_eq!(binomial(10, 3).unwrap(), b(120));
        assert_eq!(permutation(5, 2).unwrap(), b(20));
        assert_eq!(binomial(5, 7).unwrap(), b(0));
    }

    #[test]
    fn report() {
        let r = number_theory_report(&b(360)).unwrap();
        assert_eq!(r.get("prime").unwrap(), "false");
        assert!(r.get("factors").unwrap().contains("2"));
    }
}
