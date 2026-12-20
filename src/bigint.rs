//! 任意精度整数（可信内核基础层）。
//!
//! 表示：符号位 + 幅度，幅度为 u32 肢（limb）小端数组，基数 2^32。
//! 不变式：`mag` 不含高位零；数值 0 表示为 `mag` 为空且 `neg == false`。
//!
//! 本文件是可信计算基（TCB）的一部分，实现 Knuth TAOCP Vol.2 的 Algorithm D 除法。

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Rem, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct BigInt {
    pub neg: bool,
    /// 小端 u32 肢，基数 2^32，无尾随零。
    pub mag: Vec<u32>,
}

fn trim(mut v: Vec<u32>) -> Vec<u32> {
    while v.last() == Some(&0) {
        v.pop();
    }
    v
}

fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut r = Vec::with_capacity(n + 1);
    let mut carry: u64 = 0;
    for i in 0..n {
        let x = *a.get(i).unwrap_or(&0) as u64;
        let y = *b.get(i).unwrap_or(&0) as u64;
        let s = x + y + carry;
        r.push((s & 0xFFFF_FFFF) as u32);
        carry = s >> 32;
    }
    if carry > 0 {
        r.push(carry as u32);
    }
    trim(r)
}

/// 要求 a >= b（按幅度）
fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut r = Vec::with_capacity(a.len());
    let mut borrow: i64 = 0;
    for i in 0..a.len() {
        let x = a[i] as i64;
        let y = *b.get(i).unwrap_or(&0) as i64;
        let d = x - y - borrow;
        if d < 0 {
            r.push((d + (1i64 << 32)) as u32);
            borrow = 1;
        } else {
            r.push(d as u32);
            borrow = 0;
        }
    }
    debug_assert_eq!(borrow, 0, "sub_mag 要求 a >= b");
    trim(r)
}

fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut r = vec![0u32; a.len() + b.len()];
    for i in 0..a.len() {
        let mut carry: u64 = 0;
        let ai = a[i] as u64;
        for j in 0..b.len() {
            let t = ai * (b[j] as u64) + (r[i + j] as u64) + carry;
            r[i + j] = (t & 0xFFFF_FFFF) as u32;
            carry = t >> 32;
        }
        let mut k = i + b.len();
        while carry > 0 {
            let t = (r[k] as u64) + carry;
            r[k] = (t & 0xFFFF_FFFF) as u32;
            carry = t >> 32;
            k += 1;
        }
    }
    trim(r)
}

/// 左移 s 位（0 <= s < 32），结果长度与输入相同（丢弃溢出）。
fn shl(a: &[u32], s: u32) -> Vec<u32> {
    if s == 0 {
        return a.to_vec();
    }
    let mut r = vec![0u32; a.len()];
    let mut carry: u32 = 0;
    for i in 0..a.len() {
        r[i] = (a[i] << s) | carry;
        carry = a[i] >> (32 - s);
    }
    r
}

/// 左移 s 位并保留溢出的最高肢，结果长度 = a.len() + 1。
fn shl_ext(a: &[u32], s: u32) -> Vec<u32> {
    if a.is_empty() {
        return vec![0];
    }
    let mut v = shl(a, s);
    let top = if s == 0 { 0 } else { a[a.len() - 1] >> (32 - s) };
    v.push(top);
    v
}

fn shr(a: &[u32], s: u32) -> Vec<u32> {
    if s == 0 {
        return trim(a.to_vec());
    }
    let mut r = vec![0u32; a.len()];
    for i in 0..a.len() {
        let hi = if i + 1 < a.len() { a[i + 1] } else { 0 };
        r[i] = (a[i] >> s) | (hi << (32 - s));
    }
    trim(r)
}

/// Knuth Algorithm D。要求 b 非空（b != 0）。返回 (商, 余数)，均非负。
fn divmod_mag(u: &[u32], v: &[u32]) -> (Vec<u32>, Vec<u32>) {
    assert!(!v.is_empty(), "除数为零");
    let n = v.len();
    if cmp_mag(u, v) == Ordering::Less {
        return (Vec::new(), u.to_vec());
    }
    if n == 1 {
        let d = v[0] as u64;
        let mut q = vec![0u32; u.len()];
        let mut rem: u64 = 0;
        for i in (0..u.len()).rev() {
            let cur = (rem << 32) | (u[i] as u64);
            q[i] = (cur / d) as u32;
            rem = cur % d;
        }
        return (trim(q), trim(vec![rem as u32]));
    }

    let shift = v[n - 1].leading_zeros();
    let vn = shl(v, shift);
    let mut un = shl_ext(u, shift);
    let m = u.len() - n;
    let mut q = vec![0u32; m + 1];
    let base: u64 = 1 << 32;

    for j in (0..=m).rev() {
        let top = ((un[j + n] as u64) << 32) | (un[j + n - 1] as u64);
        let mut qhat = top / (vn[n - 1] as u64);
        let mut rhat = top % (vn[n - 1] as u64);
        loop {
            if qhat >= base
                || qhat * (vn[n - 2] as u64) > ((rhat << 32) | (un[j + n - 2] as u64))
            {
                qhat -= 1;
                rhat += vn[n - 1] as u64;
                if rhat >= base {
                    break;
                }
            } else {
                break;
            }
        }

        // 乘减
        let mut carry: u64 = 0;
        let mut borrow: i64 = 0;
        for i in 0..n {
            let p = qhat * (vn[i] as u64) + carry;
            carry = p >> 32;
            let d = (un[i + j] as i64) - ((p & 0xFFFF_FFFF) as i64) - borrow;
            if d < 0 {
                un[i + j] = (d + (1i64 << 32)) as u32;
                borrow = 1;
            } else {
                un[i + j] = d as u32;
                borrow = 0;
            }
        }
        let d = (un[j + n] as i64) - (carry as i64) - borrow;
        if d < 0 {
            un[j + n] = (d + (1i64 << 32)) as u32;
            borrow = 1;
        } else {
            un[j + n] = d as u32;
            borrow = 0;
        }

        if borrow != 0 {
            // 估计过大，加回一次
            qhat -= 1;
            let mut c: u64 = 0;
            for i in 0..n {
                let s = (un[i + j] as u64) + (vn[i] as u64) + c;
                un[i + j] = (s & 0xFFFF_FFFF) as u32;
                c = s >> 32;
            }
            un[j + n] = ((un[j + n] as u64) + c) as u32;
        }
        q[j] = qhat as u32;
    }

    let r = shr(&un[0..n], shift);
    (trim(q), r)
}

impl BigInt {
    pub fn zero() -> Self {
        BigInt { neg: false, mag: Vec::new() }
    }
    pub fn one() -> Self {
        BigInt { neg: false, mag: vec![1] }
    }
    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let u = v.unsigned_abs();
        let mut mag = Vec::new();
        let mut x = u;
        while x > 0 {
            mag.push((x & 0xFFFF_FFFF) as u32);
            x >>= 32;
        }
        BigInt { neg, mag }
    }
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    pub fn is_one(&self) -> bool {
        !self.neg && self.mag.len() == 1 && self.mag[0] == 1
    }
    pub fn is_neg(&self) -> bool {
        self.neg && !self.mag.is_empty()
    }
    pub fn abs(&self) -> Self {
        BigInt { neg: false, mag: self.mag.clone() }
    }
    pub fn signum_i8(&self) -> i8 {
        if self.is_zero() {
            0
        } else if self.neg {
            -1
        } else {
            1
        }
    }
    pub fn bits(&self) -> usize {
        match self.mag.last() {
            None => 0,
            Some(t) => (self.mag.len() - 1) * 32 + (32 - t.leading_zeros() as usize),
        }
    }

    pub fn pow(&self, mut e: u64) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
        while e > 0 {
            if e & 1 == 1 {
                acc = &acc * &base;
            }
            e >>= 1;
            if e > 0 {
                base = &base * &base;
            }
        }
        acc
    }

    /// 精确整数平方根（向下取整），牛顿迭代。
    pub fn isqrt(&self) -> BigInt {
        if self.is_zero() {
            return BigInt::zero();
        }
        if self.is_neg() {
            return BigInt::zero();
        }
        let bits = self.bits();
        let mut x = BigInt::one();
        // 初始估计 2^ceil(bits/2)
        let shift = (bits / 2) + 1;
        for _ in 0..shift {
            x = &x * &BigInt::from_i64(2);
        }
        loop {
            // y = (x + self/x) / 2
            let y = &(&x + &(&*self / &x)) / &BigInt::from_i64(2);
            if y >= x {
                return x;
            }
            x = y;
        }
    }

    pub fn is_perfect_square(&self) -> bool {
        if self.is_neg() {
            return false;
        }
        let r = self.isqrt();
        &r * &r == *self
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.abs();
        let mut b = other.abs();
        while !b.is_zero() {
            let r = &a % &b;
            a = b;
            b = r;
        }
        a
    }

    pub fn to_i64(&self) -> Option<i64> {
        if self.mag.len() > 2 {
            return None;
        }
        let mut u: u64 = 0;
        for (i, l) in self.mag.iter().enumerate() {
            u |= (*l as u64) << (32 * i);
        }
        if self.neg {
            if u > (i64::MAX as u64) + 1 {
                None
            } else {
                Some((u as i128 * -1i128) as i64)
            }
        } else if u > i64::MAX as u64 {
            None
        } else {
            Some(u as i64)
        }
    }

    pub fn from_dec_str(s: &str) -> Option<Self> {
        let s = s.trim();
        let (neg, digits) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else if let Some(r) = s.strip_prefix('+') {
            (false, r)
        } else {
            (false, s)
        };
        if digits.is_empty() {
            return None;
        }
        let mut acc = Self::zero();
        let chunk = 9usize;
        let bytes = digits.as_bytes();
        if !bytes.iter().all(|c| c.is_ascii_digit()) {
            return None;
        }
        let mut i = 0;
        while i < bytes.len() {
            let end = (i + chunk).min(bytes.len());
            let part = &digits[i..end];
            let scale = Self::from_i64(10i64.pow((end - i) as u32));
            acc = &(&acc * &scale) + &Self::from_dec_str_simple(part);
            i = end;
        }
        if acc.is_zero() {
            return Some(Self::zero());
        }
        Some(BigInt { neg, mag: acc.mag })
    }

    fn from_dec_str_simple(s: &str) -> Self {
        let mut v: u64 = 0;
        for c in s.bytes() {
            v = v * 10 + (c - b'0') as u64;
        }
        Self::from_i64(v as i64)
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let mut chunks: Vec<u32> = Vec::new();
        let mut cur = self.mag.clone();
        let nine = vec![1_000_000_000u32];
        while !cur.is_empty() {
            let (q, r) = divmod_mag(&cur, &nine);
            chunks.push(if r.is_empty() { 0 } else { r[0] });
            cur = q;
        }
        let mut s = String::new();
        if self.neg {
            s.push('-');
        }
        let last = chunks.len() - 1;
        s.push_str(&chunks[last].to_string());
        for i in (0..last).rev() {
            s.push_str(&format!("{:09}", chunks[i]));
        }
        write!(f, "{}", s)
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_neg(), other.is_neg()) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_mag(&self.mag, &other.mag),
            (true, true) => cmp_mag(&other.mag, &self.mag),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn signed_add(a: &BigInt, b: &BigInt) -> BigInt {
    if a.neg == b.neg {
        let mag = add_mag(&a.mag, &b.mag);
        if mag.is_empty() {
            return BigInt::zero();
        }
        return BigInt { neg: a.neg, mag };
    }
    match cmp_mag(&a.mag, &b.mag) {
        Ordering::Equal => BigInt::zero(),
        Ordering::Greater => {
            let mag = sub_mag(&a.mag, &b.mag);
            if mag.is_empty() {
                BigInt::zero()
            } else {
                BigInt { neg: a.neg, mag }
            }
        }
        Ordering::Less => {
            let mag = sub_mag(&b.mag, &a.mag);
            if mag.is_empty() {
                BigInt::zero()
            } else {
                BigInt { neg: b.neg, mag }
            }
        }
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else {
            BigInt { neg: !self.neg, mag: self.mag.clone() }
        }
    }
}
impl Neg for BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        (&self).neg()
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, o: &BigInt) -> BigInt {
        signed_add(self, o)
    }
}
impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, o: &BigInt) -> BigInt {
        signed_add(self, &(-o))
    }
}
impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, o: &BigInt) -> BigInt {
        let mag = mul_mag(&self.mag, &o.mag);
        if mag.is_empty() {
            BigInt::zero()
        } else {
            BigInt { neg: self.neg != o.neg, mag }
        }
    }
}
impl Div for &BigInt {
    type Output = BigInt;
    fn div(self, o: &BigInt) -> BigInt {
        assert!(!o.is_zero(), "BigInt 除零");
        let (q, _) = divmod_mag(&self.mag, &o.mag);
        if q.is_empty() {
            BigInt::zero()
        } else {
            BigInt { neg: self.neg != o.neg, mag: q }
        }
    }
}
impl Rem for &BigInt {
    type Output = BigInt;
    fn rem(self, o: &BigInt) -> BigInt {
        assert!(!o.is_zero(), "BigInt 模零");
        let (_, r) = divmod_mag(&self.mag, &o.mag);
        if r.is_empty() {
            BigInt::zero()
        } else {
            // 余数符号跟随被除数
            BigInt { neg: self.neg, mag: r }
        }
    }
}

macro_rules! binop_owned {
    ($t:ty, $tr:ident, $m:ident) => {
        impl $tr<$t> for $t {
            type Output = BigInt;
            fn $m(self, o: $t) -> BigInt {
                (&self).$m(&o)
            }
        }
        impl $tr<&$t> for $t {
            type Output = BigInt;
            fn $m(self, o: &$t) -> BigInt {
                (&self).$m(o)
            }
        }
        impl $tr<$t> for &$t {
            type Output = BigInt;
            fn $m(self, o: $t) -> BigInt {
                self.$m(&o)
            }
        }
    };
}
binop_owned!(BigInt, Add, add);
binop_owned!(BigInt, Sub, sub);
binop_owned!(BigInt, Mul, mul);
binop_owned!(BigInt, Div, div);
binop_owned!(BigInt, Rem, rem);

#[cfg(test)]
mod tests {
    use super::*;

    fn b(v: i64) -> BigInt {
        BigInt::from_i64(v)
    }
    fn s(v: &str) -> BigInt {
        BigInt::from_dec_str(v).unwrap()
    }

    #[test]
    fn basic_arith() {
        assert_eq!((b(12) + b(-5)).to_string(), "7");
        assert_eq!((b(12) - b(-5)).to_string(), "17");
        assert_eq!((b(-7) * b(6)).to_string(), "-42");
        assert_eq!((b(-7) / b(2)).to_string(), "-3");
        assert_eq!((b(-7) % b(2)).to_string(), "-1");
    }

    #[test]
    fn knuth_d_random() {
        // 用确定性伪随机做交叉验证：a = q*b + r 且 0 <= r < b
        let mut seed: u64 = 0x1234_5678_9ABC_DEF0;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        for _ in 0..400 {
            let la = (next() % 12) as usize;
            let lb = (next() % 6) as usize + 1;
            let mut am: Vec<u32> = Vec::new();
            for _ in 0..la {
                am.push(next() as u32);
            }
            let mut bm: Vec<u32> = Vec::new();
            for _ in 0..lb {
                bm.push(next() as u32);
            }
            let am = trim(am);
            let bm = trim(bm);
            if bm.is_empty() {
                continue;
            }
            let a = BigInt { neg: false, mag: am.clone() };
            let bb = BigInt { neg: false, mag: bm.clone() };
            let (q, r) = divmod_mag(&am, &bm);
            let qb = BigInt { neg: false, mag: q };
            let rb = BigInt { neg: false, mag: r };
            assert_eq!(&(&qb * &bb) + &rb, a, "a={} b={}", a, bb);
            assert!(rb < bb);
        }
    }

    #[test]
    fn huge_dec_roundtrip() {
        let x = s("123456789012345678901234567890123456789");
        let y = s("987654321098765432109876543210");
        let p = &x * &y;
        // 期望值由 CPython 独立核对
        assert_eq!(
            p.to_string(),
            "121932631137021795226185032733744855963362292333223746380111126352690"
        );
    }

    #[test]
    fn gcd_and_pow() {
        assert_eq!(s("48").gcd(&s("180")).to_string(), "12");
        assert_eq!(b(2).pow(100).to_string(), "1267650600228229401496703205376");
    }

    #[test]
    fn negative_gcd_sign() {
        assert_eq!(b(-12).gcd(&b(-18)).to_string(), "6");
    }
}
