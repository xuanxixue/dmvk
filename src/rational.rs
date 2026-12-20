//! 精确有理数（可信内核基础层）。
//!
//! 不变式：分母严格为正，且 gcd(|num|, den) = 1；零唯一表示为 num=0, den=1。

use crate::bigint::BigInt;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Rational {
    pub num: BigInt,
    pub den: BigInt,
}

impl Rational {
    pub fn zero() -> Self {
        Rational { num: BigInt::zero(), den: BigInt::one() }
    }
    pub fn one() -> Self {
        Rational { num: BigInt::one(), den: BigInt::one() }
    }
    pub fn from_i64(n: i64) -> Self {
        Rational { num: BigInt::from_i64(n), den: BigInt::one() }
    }
    pub fn new(num: BigInt, den: BigInt) -> Result<Self, String> {
        if den.is_zero() {
            return Err("有理数分母为零".into());
        }
        let mut n = num;
        let mut d = den;
        if d.is_neg() {
            n = -n;
            d = -d;
        }
        if n.is_zero() {
            return Ok(Rational::zero());
        }
        let g = n.gcd(&d);
        if !g.is_one() {
            n = &n / &g;
            d = &d / &g;
        }
        Ok(Rational { num: n, den: d })
    }
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }
    pub fn is_one(&self) -> bool {
        self.num.is_one() && self.den.is_one()
    }
    pub fn is_neg(&self) -> bool {
        self.num.is_neg()
    }
    pub fn abs(&self) -> Self {
        Rational { num: self.num.abs(), den: self.den.clone() }
    }
    pub fn recip(&self) -> Result<Self, String> {
        if self.is_zero() {
            return Err("零没有倒数".into());
        }
        Rational::new(self.den.clone(), self.num.clone())
    }
    pub fn pow(&self, e: i64) -> Result<Self, String> {
        if e == 0 {
            return Ok(Rational::one());
        }
        if e < 0 {
            return self.recip()?.pow(-e);
        }
        let n = self.num.pow(e as u64);
        let d = self.den.pow(e as u64);
        Rational::new(n, d)
    }
    /// 解析 "p/q" 或 "p" 形式的字符串
    pub fn from_dec_str(s: &str) -> Option<Self> {
        let s = s.trim();
        if let Some(i) = s.find('/') {
            let n = BigInt::from_dec_str(&s[..i])?;
            let d = BigInt::from_dec_str(&s[i + 1..])?;
            Rational::new(n, d).ok()
        } else {
            let n = BigInt::from_dec_str(s)?;
            Rational::new(n, BigInt::one()).ok()
        }
    }
    /// 精确整除判定
    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }
    /// 尝试转为 i64（仅当分母为 1 且幅度可表示）
    pub fn to_i64(&self) -> Option<i64> {
        if !self.den.is_one() {
            return None;
        }
        self.num.to_i64()
    }
    /// 精确比较（不引入浮点）
    pub fn cmp_exact(&self, o: &Self) -> Ordering {
        (&self.num * &o.den).cmp(&(&o.num * &self.den))
    }
    pub fn is_nonneg(&self) -> bool {
        !self.num.is_neg()
    }
    pub fn is_pos(&self) -> bool {
        !self.num.is_neg() && !self.num.is_zero()
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}
impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Rational {
    fn cmp(&self, o: &Self) -> Ordering {
        self.cmp_exact(o)
    }
}

impl Neg for &Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        Rational { num: -(&self.num), den: self.den.clone() }
    }
}
impl Neg for Rational {
    type Output = Rational;
    fn neg(self) -> Rational {
        (&self).neg()
    }
}

impl Add for &Rational {
    type Output = Rational;
    fn add(self, o: &Rational) -> Rational {
        let n = &(&self.num * &o.den) + &(&o.num * &self.den);
        let d = &self.den * &o.den;
        Rational::new(n, d).expect("加法分母非零")
    }
}
impl Sub for &Rational {
    type Output = Rational;
    fn sub(self, o: &Rational) -> Rational {
        let n = &(&self.num * &o.den) - &(&o.num * &self.den);
        let d = &self.den * &o.den;
        Rational::new(n, d).expect("减法分母非零")
    }
}
impl Mul for &Rational {
    type Output = Rational;
    fn mul(self, o: &Rational) -> Rational {
        Rational::new(&self.num * &o.num, &self.den * &o.den).expect("乘法分母非零")
    }
}
impl Div for &Rational {
    type Output = Rational;
    fn div(self, o: &Rational) -> Rational {
        if o.is_zero() {
            panic!("有理数除零");
        }
        Rational::new(&self.num * &o.den, &self.den * &o.num).expect("除法分母非零")
    }
}

macro_rules! rat_owned {
    ($tr:ident, $m:ident) => {
        impl $tr<Rational> for Rational {
            type Output = Rational;
            fn $m(self, o: Rational) -> Rational {
                (&self).$m(&o)
            }
        }
        impl $tr<&Rational> for Rational {
            type Output = Rational;
            fn $m(self, o: &Rational) -> Rational {
                (&self).$m(o)
            }
        }
        impl $tr<Rational> for &Rational {
            type Output = Rational;
            fn $m(self, o: Rational) -> Rational {
                self.$m(&o)
            }
        }
    };
}
rat_owned!(Add, add);
rat_owned!(Sub, sub);
rat_owned!(Mul, mul);
rat_owned!(Div, div);

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i64, d: i64) -> Rational {
        Rational::new(BigInt::from_i64(n), BigInt::from_i64(d)).unwrap()
    }

    #[test]
    fn normalize() {
        assert_eq!(r(6, 8).to_string(), "3/4");
        assert_eq!(r(-6, -8).to_string(), "3/4");
        assert_eq!(r(6, -8).to_string(), "-3/4");
        assert_eq!(r(0, 5).to_string(), "0");
    }

    #[test]
    fn zero_den_rejected() {
        assert!(Rational::new(BigInt::one(), BigInt::zero()).is_err());
    }

    #[test]
    fn arith_exact() {
        assert_eq!((r(1, 3) + r(1, 6)).to_string(), "1/2");
        assert_eq!((r(1, 3) - r(1, 3)).to_string(), "0");
        assert_eq!((r(2, 3) * r(3, 4)).to_string(), "1/2");
        assert_eq!((r(2, 3) / r(4, 3)).to_string(), "1/2");
    }

    #[test]
    fn order() {
        assert!(r(1, 3) < r(1, 2));
        assert!(r(-1, 3) < r(0, 1));
        assert_eq!(r(2, 4).cmp(&r(1, 2)), Ordering::Equal);
    }

    #[test]
    fn pow_neg() {
        assert_eq!(r(2, 3).pow(-2).unwrap().to_string(), "9/4");
        assert_eq!(r(5, 1).pow(0).unwrap().to_string(), "1");
    }
}
