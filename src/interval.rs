//! 严格区间算术。
//!
//! 目标：给定一个表达式在某个精确点上的取值，给出**必然包含真值**的区间。
//! 若区间不含 0，则符号被严格确定；若区间含 0，则**不下结论**（返回 None）。
//!
//! 严格性来源：
//!   1. 代数运算（+ - * / sqrt）使用 IEEE-754 舍入结果，再用 next_down / next_up
//!      向外扩宽一个 ulp，保证真值落在区间内。
//!   2. 超越函数（exp / ln / sin / cos）用 Taylor 级数展开，
//!      余项界由 Lagrange 余项公式给出，**不含任何对 libm 精度的假设**。
//!   3. 有理数 → f64 的转换通过精确比较确定舍入方向。

use crate::bigint::BigInt;
use crate::rational::Rational;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Iv {
    pub lo: f64,
    pub hi: f64,
}

/// 严格向外扩宽一个 ulp（IEEE-754 双精度）。
///
/// 用位操作实现，不依赖 `f64::next_up` / `next_down`（后者需要 Rust 1.86+），
/// 语义与标准库一致：正数向 +∞ 走，负数向 −∞ 走，±0 分别落到最小正/负正规数。
fn dn(x: f64) -> f64 {
    if x.is_nan() {
        return f64::NEG_INFINITY;
    }
    if x == f64::NEG_INFINITY {
        return x;
    }
    if x == 0.0 {
        // ±0.0 → 最小的负 subnormal（向下）
        return f64::from_bits(1u64 << 63 | 1);
    }
    let bits = x.to_bits();
    if x > 0.0 {
        f64::from_bits(bits - 1)
    } else {
        f64::from_bits(bits + 1)
    }
}

fn up(x: f64) -> f64 {
    if x.is_nan() {
        return f64::INFINITY;
    }
    if x == f64::INFINITY {
        return x;
    }
    if x == 0.0 {
        // ±0.0 → 最小的正 subnormal（向上）
        return f64::from_bits(1);
    }
    let bits = x.to_bits();
    if x > 0.0 {
        f64::from_bits(bits + 1)
    } else {
        f64::from_bits(bits - 1)
    }
}

/// π 的严格区间（硬编码的数学常数界，lo < π < hi）
pub const PI_LO: f64 = 3.141592653589793;
/// ln 2 的严格区间
pub const LN2_LO: f64 = 0.6931471805599453;

impl Iv {
    pub fn exact(x: f64) -> Iv {
        Iv { lo: x, hi: x }
    }
    pub fn new(lo: f64, hi: f64) -> Iv {
        Iv { lo, hi }
    }
    pub fn pi() -> Iv {
        Iv { lo: PI_LO, hi: up(PI_LO) }
    }
    pub fn ln2() -> Iv {
        Iv { lo: LN2_LO, hi: up(LN2_LO) }
    }
    pub fn zero() -> Iv {
        Iv { lo: 0.0, hi: 0.0 }
    }
    pub fn one() -> Iv {
        Iv { lo: 1.0, hi: 1.0 }
    }

    pub fn width(&self) -> f64 {
        self.hi - self.lo
    }
    pub fn contains_zero(&self) -> bool {
        self.lo <= 0.0 && self.hi >= 0.0
    }
    /// 严格符号：区间完全在 0 的同一侧时返回 Some(±1)；区间退化为 0 返回 Some(0)；
    /// 区间含 0 且非退化返回 None（无法下结论）。
    pub fn sign(&self) -> Option<i8> {
        if self.lo > 0.0 {
            Some(1)
        } else if self.hi < 0.0 {
            Some(-1)
        } else if self.lo == 0.0 && self.hi == 0.0 {
            Some(0)
        } else {
            None
        }
    }
    pub fn is_finite(&self) -> bool {
        self.lo.is_finite() && self.hi.is_finite()
    }

    pub fn neg(&self) -> Iv {
        Iv { lo: -self.hi, hi: -self.lo }
    }

    pub fn add(&self, o: &Iv) -> Iv {
        Iv { lo: dn(self.lo + o.lo), hi: up(self.hi + o.hi) }
    }
    pub fn sub(&self, o: &Iv) -> Iv {
        Iv { lo: dn(self.lo - o.hi), hi: up(self.hi - o.lo) }
    }
    pub fn mul(&self, o: &Iv) -> Iv {
        let p = [
            self.lo * o.lo,
            self.lo * o.hi,
            self.hi * o.lo,
            self.hi * o.hi,
        ];
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        for v in p {
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        Iv { lo: dn(lo), hi: up(hi) }
    }
    /// 除法。要求 0 不在除数区间内。
    pub fn div(&self, o: &Iv) -> Option<Iv> {
        if o.contains_zero() {
            return None;
        }
        let q = [
            self.lo / o.lo,
            self.lo / o.hi,
            self.hi / o.lo,
            self.hi / o.hi,
        ];
        let mut lo = f64::INFINITY;
        let mut hi = f64::NEG_INFINITY;
        for v in q {
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        Some(Iv { lo: dn(lo), hi: up(hi) })
    }

    pub fn pow_int(&self, mut e: i64) -> Option<Iv> {
        if e == 0 {
            return Some(Iv::one());
        }
        if e < 0 {
            let r = self.pow_int(-e)?;
            return Iv::one().div(&r);
        }
        let mut acc = Iv::one();
        let mut base = *self;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        Some(acc)
    }

    /// sqrt：IEEE-754 保证正确舍入，再向外扩宽。
    pub fn sqrt(&self) -> Option<Iv> {
        if self.lo < 0.0 {
            return None;
        }
        Some(Iv { lo: dn(self.lo.sqrt()), hi: up(self.hi.sqrt()) })
    }

    // ------------------------------------------------------------ 超越函数

    /// exp 的严格包络。
    ///
    /// 对 x ≥ 0：exp(x) = S + R，0 ≤ R ≤ q·exp(x)，其中 q = x^(N+1)/(N+1)!，
    /// 因此 exp(x) ≤ S/(1-q)（要求 q < 1）。下界为 S。
    /// 对 x < 0：余项 |R| ≤ q（因 e^ξ ≤ 1），故 exp(x) ∈ [S-q, S+q]。
    pub fn exp(&self) -> Option<Iv> {
        let lo = self.exp_point(self.lo)?;
        let hi = self.exp_point(self.hi)?;
        // exp 单调递增
        Some(Iv { lo: lo.lo, hi: hi.hi })
    }

    fn exp_point(&self, x: f64) -> Option<Iv> {
        if !x.is_finite() || x > 700.0 {
            return None;
        }
        let neg = x < 0.0;
        let mut v = x.abs();
        // 范围约化：exp(2v) = exp(v)^2，递归到 |v| <= 4
        let mut halves = 0u32;
        while v > 4.0 && halves < 12 {
            v /= 2.0;
            halves += 1;
        }
        if v > 4.0 {
            return None;
        }
        let mut res = Self::exp_taylor_small(v)?;
        for _ in 0..halves {
            res = res.mul(&res);
        }
        if neg {
            // exp(-v) = 1/exp(v)，比交替级数收敛更好
            return Iv::one().div(&res);
        }
        Some(res)
    }

    /// |v| <= 4 的 exp Taylor 包络。
    ///
    /// exp(v) = S + R，0 <= R <= q*exp(v)，q = v^(N+1)/(N+1)! < 1
    /// => exp(v) ∈ [S, S/(1-q)]，完全自洽，不依赖 libm。
    fn exp_taylor_small(v: f64) -> Option<Iv> {
        if v < 0.0 || v > 4.0 {
            return None;
        }
        let n_terms = 60;
        let mut s = Iv::zero();
        let mut term = Iv::one();
        for n in 0..=n_terms {
            if n > 0 {
                term = term.mul(&Iv::exact(v)).div(&Iv::exact(n as f64))?;
            }
            s = s.add(&term);
        }
        // 余项界 q = v^(N+1)/(N+1)!
        let q = term.mul(&Iv::exact(v)).div(&Iv::exact((n_terms + 1) as f64))?;
        if q.hi >= 1.0 {
            return None;
        }
        let denom = Iv { lo: dn(1.0 - q.hi), hi: up(1.0 - q.lo) };
        if denom.lo <= 0.0 {
            return None;
        }
        let upper = s.div(&denom)?;
        Some(Iv { lo: dn(s.lo), hi: up(upper.hi) })
    }

    /// ln 的严格包络。区间必须严格为正。
    ///
    /// 做法：x = 2^k · m，m ∈ [0.5, 1)，ln x = k·ln2 + ln m；
    /// ln m = 2·atanh(u)，u = (m-1)/(m+1)，|u| ≤ 1/3，
    /// Taylor 余项 |R| ≤ 2·|u|^(2N+3) / ((2N+3)(1-u²))。
    pub fn ln(&self) -> Option<Iv> {
        if self.lo <= 0.0 {
            return None;
        }
        let a = self.ln_point(self.lo)?;
        let b = self.ln_point(self.hi)?;
        // ln 单调递增
        Some(Iv { lo: a.lo, hi: b.hi })
    }

    fn ln_point(&self, x: f64) -> Option<Iv> {
        if x <= 0.0 || !x.is_finite() {
            return None;
        }
        // 精确分解 x = m · 2^e，m ∈ [1,2)
        let bits = x.to_bits();
        let mut e = ((bits >> 52) & 0x7FF) as i64 - 1023;
        let mut m = f64::from_bits((bits & 0x000F_FFFF_FFFF_FFFF) | 0x3FF0_0000_0000_0000);
        if bits >> 63 != 0 {
            return None;
        }
        if m >= 2.0 {
            m /= 2.0;
            e += 1;
        }
        // m ∈ [1,2)，为让 |u| ≤ 1/3 保持收敛
        let mm = Iv::exact(m);
        let one = Iv::one();
        let u = mm.sub(&one).div(&mm.add(&one))?;
        let u2 = u.mul(&u);
        let mut s = Iv::zero();
        let mut p = u;
        let n_terms = 40usize;
        for k in 0..n_terms {
            let d = (2 * k + 1) as f64;
            s = s.add(&p.div(&Iv::exact(d))?);
            p = p.mul(&u2);
        }
        let two = Iv::exact(2.0);
        let base = two.mul(&s);
        // 余项界：2·|u|^(2N+1)/((2N+1)(1-u²))，其中 p = u^(2N+1)
        let uu = u2.hi.abs();
        if uu >= 1.0 {
            return None;
        }
        let d = (2 * n_terms + 1) as f64;
        let rem = two
            .mul(&p)
            .div(&Iv { lo: dn(d * (1.0 - uu)), hi: up(d * (1.0 - uu)) })?;
        let lnm = Iv { lo: dn(base.lo - rem.hi), hi: up(base.hi + rem.hi) };
        let k = Iv::exact(e as f64);
        Some(lnm.add(&k.mul(&Iv::ln2())))
    }

    /// sin 的严格包络。先做 2π 范围约化，再用 Taylor + Lagrange 余项。
    pub fn sin(&self) -> Option<Iv> {
        let two_pi = Iv::pi().mul(&Iv::exact(2.0));
        // 约化到 [-π, π]
        let mut k_lo = (self.lo / two_pi.hi).floor();
        let mut k_hi = (self.hi / two_pi.lo).floor();
        if k_lo > k_hi {
            std::mem::swap(&mut k_lo, &mut k_hi);
        }
        // 取一个共同的整数倍
        let k = k_hi;
        let shift = two_pi.mul(&Iv::exact(k));
        let r = self.sub(&shift);
        // 若约化后区间宽度仍 ≥ 2π，直接返回 [-1,1]
        if r.width() >= two_pi.lo {
            return Some(Iv { lo: -1.0, hi: 1.0 });
        }
        sin_taylor(&r).map(|(s, _)| s)
    }

    /// cos 的严格包络。
    pub fn cos(&self) -> Option<Iv> {
        let two_pi = Iv::pi().mul(&Iv::exact(2.0));
        let mut k_lo = (self.lo / two_pi.hi).floor();
        let mut k_hi = (self.hi / two_pi.lo).floor();
        if k_lo > k_hi {
            std::mem::swap(&mut k_lo, &mut k_hi);
        }
        let k = k_hi;
        let shift = two_pi.mul(&Iv::exact(k));
        let r = self.sub(&shift);
        if r.width() >= two_pi.lo {
            return Some(Iv { lo: -1.0, hi: 1.0 });
        }
        sin_taylor(&r).map(|(_, c)| c)
    }
}

/// sin 与 cos 的 Taylor 展开（同时给出），余项界 |R| ≤ |x|^(N+1)/(N+1)!。
fn sin_taylor(x: &Iv) -> Option<(Iv, Iv)> {
    let ax = Iv { lo: x.lo.abs().min(x.hi.abs()), hi: x.lo.abs().max(x.hi.abs()) };
    if ax.hi > 64.0 {
        return None;
    }
    let x2 = x.mul(x);
    let n_terms = 30usize;

    // sin = Σ (-1)^n x^(2n+1)/(2n+1)!
    let mut s = Iv::zero();
    let mut p = *x;
    let mut rem_s = Iv::zero();
    for k in 0..n_terms {
        if k > 0 {
            // 从 (2k-1)! 递推到 (2k+1)!：乘 (2k)(2k+1)
            let d = ((2 * k) * (2 * k + 1)) as f64;
            p = p.mul(&x2).div(&Iv::exact(d))?;
        }
        if k % 2 == 0 {
            s = s.add(&p);
        } else {
            s = s.sub(&p);
        }
        rem_s = p;
    }
    // 余项界：下一项的绝对值
    let dnext = ((2 * n_terms) * (2 * n_terms + 1)) as f64;
    let r_s = rem_s.mul(&x2).div(&Iv::exact(dnext))?;
    let s_out = Iv { lo: dn(s.lo - r_s.hi.abs()), hi: up(s.hi + r_s.hi.abs()) };

    // cos = Σ (-1)^n x^(2n)/(2n)!
    let mut c = Iv::zero();
    let mut q = Iv::one();
    let mut rem_c = Iv::one();
    for k in 0..n_terms {
        if k > 0 {
            // 从 (2k-2)! 递推到 (2k)!：乘 (2k-1)(2k)
            let d = ((2 * k - 1) * (2 * k)) as f64;
            q = q.mul(&x2).div(&Iv::exact(d))?;
        }
        if k % 2 == 0 {
            c = c.add(&q);
        } else {
            c = c.sub(&q);
        }
        rem_c = q;
    }
    let dc = ((2 * n_terms - 1) * (2 * n_terms)) as f64;
    let r_c = rem_c.mul(&x2).div(&Iv::exact(dc))?;
    let c_out = Iv { lo: dn(c.lo - r_c.hi.abs()), hi: up(c.hi + r_c.hi.abs()) };

    Some((s_out, c_out))
}

// ------------------------------------------------------------------ 有理数转换

/// 把 f64 精确解码为 (尾数, 二进制指数)，值 = m · 2^e。
fn decode_f64(x: f64) -> Option<(BigInt, i64)> {
    if !x.is_finite() {
        return None;
    }
    let b = x.to_bits();
    let sign = (b >> 63) != 0;
    let e = ((b >> 52) & 0x7FF) as i64;
    let frac = b & 0x000F_FFFF_FFFF_FFFF;
    let (m, e2) = if e == 0 {
        (frac as u128, -1074i64)
    } else {
        ((frac | (1u64 << 52)) as u128, e - 1075)
    };
    let mut mb = BigInt::zero();
    // u128 → BigInt
    let lo = (m & 0xFFFF_FFFF) as u32;
    let mid = ((m >> 32) & 0xFFFF_FFFF) as u32;
    let hi = ((m >> 64) & 0xFFFF_FFFF) as u32;
    mb.mag = if hi == 0 && mid == 0 {
        vec![lo]
    } else if hi == 0 {
        vec![lo, mid]
    } else {
        vec![lo, mid, hi]
    };
    while mb.mag.last() == Some(&0) {
        mb.mag.pop();
    }
    mb.neg = sign && !mb.mag.is_empty();
    Some((mb, e2))
}

/// f64 的精确有理数值
pub fn f64_to_rational(x: f64) -> Option<Rational> {
    let (m, e2) = decode_f64(x)?;
    if e2 >= 0 {
        let scale = BigInt::from_i64(2).pow(e2 as u64);
        Rational::new(&m * &scale, BigInt::one()).ok()
    } else {
        let scale = BigInt::from_i64(2).pow((-e2) as u64);
        Rational::new(m, scale).ok()
    }
}

/// 有理数的严格区间包络。
pub fn rational_to_iv(q: &Rational) -> Option<Iv> {
    let num = bigint_to_f64_approx(&q.num)?;
    let den = bigint_to_f64_approx(&q.den)?;
    if den == 0.0 {
        return None;
    }
    let cand = num / den;
    if !cand.is_finite() {
        return None;
    }
    // 用精确有理比较确定舍入方向
    let cand_q = f64_to_rational(cand)?;
    match q.cmp_exact(&cand_q) {
        std::cmp::Ordering::Equal => Some(Iv { lo: cand, hi: cand }),
        std::cmp::Ordering::Greater => {
            // 真值 > cand
            Some(Iv { lo: cand, hi: up(cand) })
        }
        std::cmp::Ordering::Less => Some(Iv { lo: dn(cand), hi: cand }),
    }
}

/// BigInt → f64 的近似值（可能舍入，方向由调用方用精确比较确定）
fn bigint_to_f64_approx(b: &BigInt) -> Option<f64> {
    if b.is_zero() {
        return Some(0.0);
    }
    let s = b.to_string();
    let v: f64 = s.parse().ok()?;
    if v.is_finite() {
        Some(v)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn r(n: i64, d: i64) -> Rational {
        Rational::new(BigInt::from_i64(n), BigInt::from_i64(d)).unwrap()
    }

    #[test]
    fn rational_enclosure() {
        let q = r(1, 3);
        let iv = rational_to_iv(&q).unwrap();
        // 真值 1/3 必须在区间内
        let lo_q = f64_to_rational(iv.lo).unwrap();
        let hi_q = f64_to_rational(iv.hi).unwrap();
        assert!(lo_q <= q, "lo {} 应 <= 1/3", iv.lo);
        assert!(hi_q >= q, "hi {} 应 >= 1/3", iv.hi);
        assert!(iv.width() < 1e-15);
    }

    #[test]
    fn exact_binary_rational() {
        let q = r(3, 8);
        let iv = rational_to_iv(&q).unwrap();
        assert_eq!(iv.lo, iv.hi);
        assert_eq!(iv.lo, 0.375);
    }

    #[test]
    fn arith_encloses() {
        let a = rational_to_iv(&r(1, 3)).unwrap();
        let b = rational_to_iv(&r(1, 7)).unwrap();
        let s = a.add(&b);
        let truth = r(10, 21);
        let lo = f64_to_rational(s.lo).unwrap();
        let hi = f64_to_rational(s.hi).unwrap();
        assert!(lo <= truth && hi >= truth);
    }

    #[test]
    fn sign_detection() {
        assert_eq!(Iv::exact(1.0).sign(), Some(1));
        assert_eq!(Iv::exact(-1.0).sign(), Some(-1));
        assert_eq!(Iv::exact(0.0).sign(), Some(0));
        assert_eq!(Iv::new(-1.0, 1.0).sign(), None);
    }

    #[test]
    fn exp_encloses_known() {
        // e^1 ≈ 2.718281828459045
        let v = Iv::exact(1.0).exp().unwrap();
        assert!(v.lo < 2.718281828459045 && v.hi > 2.718281828459045, "{:?}", v);
        assert!(v.width() < 1e-9, "宽度 {} 过大", v.width());
    }

    #[test]
    fn exp_zero_is_one() {
        let v = Iv::exact(0.0).exp().unwrap();
        assert!(v.lo <= 1.0 && v.hi >= 1.0);
        assert!(v.width() < 1e-12);
    }

    #[test]
    fn exp_negative() {
        // e^-1 ≈ 0.36787944117144233
        let v = Iv::exact(-1.0).exp().unwrap();
        assert!(v.lo < 0.36787944117144233 && v.hi > 0.36787944117144233, "{:?}", v);
    }

    #[test]
    fn ln_encloses_known() {
        // ln(2) ≈ 0.6931471805599453
        let v = Iv::exact(2.0).ln().unwrap();
        assert!(v.lo < 0.6931471805599453 && v.hi > 0.6931471805599453, "{:?}", v);
        // ln(10) ≈ 2.302585092994046
        let w = Iv::exact(10.0).ln().unwrap();
        assert!(w.lo < 2.302585092994046 && w.hi > 2.302585092994046, "{:?}", w);
    }

    #[test]
    fn ln_rejects_nonpositive() {
        assert!(Iv::exact(0.0).ln().is_none());
        assert!(Iv::exact(-1.0).ln().is_none());
    }

    #[test]
    fn sin_cos_enclose() {
        // sin(1) ≈ 0.8414709848078965
        let s = Iv::exact(1.0).sin().unwrap();
        assert!(s.lo < 0.8414709848078965 && s.hi > 0.8414709848078965, "{:?}", s);
        // cos(1) ≈ 0.5403023058681398
        let c = Iv::exact(1.0).cos().unwrap();
        assert!(c.lo < 0.5403023058681398 && c.hi > 0.5403023058681398, "{:?}", c);
    }

    #[test]
    fn sin_range_reduction() {
        // sin(100) ≈ -0.5063656411097588
        let s = Iv::exact(100.0).sin().unwrap();
        assert!(s.lo <= -0.5063656411097588 && s.hi >= -0.5063656411097588, "{:?}", s);
        assert!(s.width() < 1e-6, "宽度 {} 过大", s.width());
    }

    #[test]
    fn sqrt_encloses() {
        let v = Iv::exact(2.0).sqrt().unwrap();
        assert!(v.lo < 1.4142135623730951 && v.hi > 1.4142135623730951);
        assert!(Iv::exact(-1.0).sqrt().is_none());
    }

    #[test]
    fn div_by_zero_interval_rejected() {
        let a = Iv::exact(1.0);
        let b = Iv::new(-1.0, 1.0);
        assert!(a.div(&b).is_none());
    }

    #[test]
    fn pythagorean_numeric() {
        // sin²+cos² 在数值上也应紧贴 1
        let s = Iv::exact(0.7).sin().unwrap();
        let c = Iv::exact(0.7).cos().unwrap();
        let sum = s.mul(&s).add(&c.mul(&c));
        assert!(sum.lo <= 1.0 && sum.hi >= 1.0, "{:?}", sum);
        assert!(sum.width() < 1e-10);
    }

    /// 手写位操作版 dn/up 必须与标准库 next_down/next_up 语义完全一致。
    /// 标准库需要 Rust 1.86+，本项目为了兼容旧编译器自己实现了等价逻辑，
    /// 这里用标准库做交叉验证（仅测试期使用，不影响生产构建）。
    #[test]
    fn ulp_helpers_match_stdlib() {
        let samples = [
            0.0f64,
            -0.0f64,
            1.0,
            -1.0,
            0.5,
            -0.5,
            f64::MIN_POSITIVE,
            -f64::MIN_POSITIVE,
            f64::from_bits(1),
            -f64::from_bits(1),
            f64::from_bits(0x8000_0000_0000_0001),
            1e308,
            -1e308,
            3.141592653589793,
            -2.718281828459045,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ];
        for &x in &samples {
            assert_eq!(dn(x).to_bits(), x.next_down().to_bits(), "dn({:e})", x);
            assert_eq!(up(x).to_bits(), x.next_up().to_bits(), "up({:e})", x);
        }
        // NaN 走特殊分支：dn → -∞，up → +∞
        assert_eq!(dn(f64::NAN), f64::NEG_INFINITY);
        assert_eq!(up(f64::NAN), f64::INFINITY);
    }
}
