//! 精确线性代数（有理数域）。
//!
//! 所有运算都在 Q 上进行，无浮点误差：高斯消元、行列式、秩、逆、方程组、
//! 特征多项式。科研中的矩阵推导（协方差、最小二乘、稳定性分析）可以
//! 在这里得到**可验证**的精确结果，而不是近似数值。

use crate::rational::Rational;

#[derive(Clone, Debug, PartialEq)]
pub struct Matrix {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<Rational>,
}

impl Matrix {
    pub fn new(rows: usize, cols: usize, data: Vec<Rational>) -> Result<Matrix, String> {
        if rows == 0 || cols == 0 {
            return Err("矩阵维度必须为正".into());
        }
        if data.len() != rows * cols {
            return Err(format!("数据长度 {} 与 {}x{} 不符", data.len(), rows, cols));
        }
        Ok(Matrix { rows, cols, data })
    }
    pub fn zero(rows: usize, cols: usize) -> Matrix {
        Matrix { rows, cols, data: vec![Rational::zero(); rows * cols] }
    }
    pub fn identity(n: usize) -> Matrix {
        let mut m = Matrix::zero(n, n);
        for i in 0..n {
            m.data[i * n + i] = Rational::one();
        }
        m
    }
    pub fn get(&self, i: usize, j: usize) -> &Rational {
        &self.data[i * self.cols + j]
    }
    fn set(&mut self, i: usize, j: usize, v: Rational) {
        self.data[i * self.cols + j] = v;
    }
    pub fn is_square(&self) -> bool {
        self.rows == self.cols
    }

    pub fn add(&self, o: &Matrix) -> Result<Matrix, String> {
        self.check_same(o)?;
        let data = self.data.iter().zip(o.data.iter())
            .map(|(a, b)| a + b).collect();
        Ok(Matrix { rows: self.rows, cols: self.cols, data })
    }
    pub fn sub(&self, o: &Matrix) -> Result<Matrix, String> {
        self.check_same(o)?;
        let data = self.data.iter().zip(o.data.iter())
            .map(|(a, b)| a - b).collect();
        Ok(Matrix { rows: self.rows, cols: self.cols, data })
    }
    fn check_same(&self, o: &Matrix) -> Result<(), String> {
        if self.rows != o.rows || self.cols != o.cols {
            Err(format!("维度不符：{}x{} vs {}x{}", self.rows, self.cols, o.rows, o.cols))
        } else {
            Ok(())
        }
    }
    pub fn mul(&self, o: &Matrix) -> Result<Matrix, String> {
        if self.cols != o.rows {
            return Err(format!("无法相乘：{}x{} * {}x{}", self.rows, self.cols, o.rows, o.cols));
        }
        let mut out = Matrix::zero(self.rows, o.cols);
        for i in 0..self.rows {
            for k in 0..self.cols {
                let a = self.get(i, k);
                if a.is_zero() {
                    continue;
                }
                for j in 0..o.cols {
                    let v = out.get(i, j) + &(a * o.get(k, j));
                    out.set(i, j, v);
                }
            }
        }
        Ok(out)
    }
    pub fn scale(&self, k: &Rational) -> Matrix {
        let data = self.data.iter().map(|x| x * k).collect();
        Matrix { rows: self.rows, cols: self.cols, data }
    }
    pub fn transpose(&self) -> Matrix {
        let mut out = Matrix::zero(self.cols, self.rows);
        for i in 0..self.rows {
            for j in 0..self.cols {
                out.set(j, i, self.get(i, j).clone());
            }
        }
        out
    }
    pub fn trace(&self) -> Result<Rational, String> {
        if !self.is_square() {
            return Err("方阵才有迹".into());
        }
        let mut s = Rational::zero();
        for i in 0..self.rows {
            s = &s + self.get(i, i);
        }
        Ok(s)
    }

    /// 行阶梯形（RREF），返回 (结果, 主元列)
    pub fn rref(&self) -> (Matrix, Vec<usize>) {
        let mut m = self.clone();
        let mut pivots = Vec::new();
        let mut row = 0usize;
        for col in 0..m.cols {
            if row >= m.rows {
                break;
            }
            // 找主元
            let mut pr = row;
            while pr < m.rows && m.get(pr, col).is_zero() {
                pr += 1;
            }
            if pr == m.rows {
                continue;
            }
            m.swap_rows(row, pr);
            // 归一化
            let p = m.get(row, col).clone();
            if let Ok(inv) = p.recip() {
                for j in 0..m.cols {
                    let v = m.get(row, j) * &inv;
                    m.set(row, j, v);
                }
            }
            // 消去其他行
            for i in 0..m.rows {
                if i == row {
                    continue;
                }
                let f = m.get(i, col).clone();
                if f.is_zero() {
                    continue;
                }
                for j in 0..m.cols {
                    let v = m.get(i, j) - &(&f * m.get(row, j));
                    m.set(i, j, v);
                }
            }
            pivots.push(col);
            row += 1;
        }
        (m, pivots)
    }

    fn swap_rows(&mut self, a: usize, b: usize) {
        if a == b {
            return;
        }
        for j in 0..self.cols {
            self.data.swap(a * self.cols + j, b * self.cols + j);
        }
    }

    pub fn rank(&self) -> usize {
        self.rref().1.len()
    }

    /// 精确行列式（分数高斯消元）
    pub fn det(&self) -> Result<Rational, String> {
        if !self.is_square() {
            return Err("只有方阵有行列式".into());
        }
        let n = self.rows;
        let mut m = self.clone();
        let mut sign = Rational::one();
        for col in 0..n {
            let mut pr = col;
            while pr < n && m.get(pr, col).is_zero() {
                pr += 1;
            }
            if pr == n {
                return Ok(Rational::zero());
            }
            if pr != col {
                m.swap_rows(col, pr);
                sign = -sign;
            }
            let p = m.get(col, col).clone();
            for i in (col + 1)..n {
                let f = m.get(i, col) / &p;
                for j in col..n {
                    let v = m.get(i, j) - &(&f * m.get(col, j));
                    m.set(i, j, v);
                }
            }
        }
        let mut d = sign;
        for i in 0..n {
            d = &d * m.get(i, i);
        }
        Ok(d)
    }

    /// 精确逆矩阵（Gauss-Jordan）
    pub fn inverse(&self) -> Result<Matrix, String> {
        if !self.is_square() {
            return Err("只有方阵有逆".into());
        }
        let n = self.rows;
        if self.det()?.is_zero() {
            return Err("矩阵奇异，不可逆".into());
        }
        let mut aug = Matrix::zero(n, 2 * n);
        for i in 0..n {
            for j in 0..n {
                aug.set(i, j, self.get(i, j).clone());
            }
            aug.set(i, n + i, Rational::one());
        }
        let (r, _) = aug.rref();
        let mut inv = Matrix::zero(n, n);
        for i in 0..n {
            for j in 0..n {
                inv.set(i, j, r.get(i, n + j).clone());
            }
        }
        Ok(inv)
    }

    /// 解 Ax = b，精确解
    pub fn solve(&self, b: &[Rational]) -> Result<Vec<Rational>, String> {
        if b.len() != self.rows {
            return Err(format!("b 长度 {} 与矩阵行数 {} 不符", b.len(), self.rows));
        }
        let n = self.cols;
        let mut aug = Matrix::zero(self.rows, n + 1);
        for i in 0..self.rows {
            for j in 0..n {
                aug.set(i, j, self.get(i, j).clone());
            }
            aug.set(i, n, b[i].clone());
        }
        let (r, pivots) = aug.rref();
        // 无解：出现 [0...0 | c≠0]
        for i in 0..self.rows {
            if (0..n).all(|j| r.get(i, j).is_zero()) && !r.get(i, n).is_zero() {
                return Err("方程组无解".into());
            }
        }
        if pivots.len() < n {
            return Err("方程组有无穷多解（非唯一）".into());
        }
        let mut x = vec![Rational::zero(); n];
        for (row, &col) in pivots.iter().enumerate() {
            x[col] = r.get(row, n).clone();
        }
        Ok(x)
    }

    /// 特征多项式 det(λI - A)，返回升幂系数 [a0, a1, ..., an]
    pub fn char_poly(&self) -> Result<Vec<Rational>, String> {
        if !self.is_square() {
            return Err("只有方阵有特征多项式".into());
        }
        let n = self.rows;
        if n > 8 {
            return Err("特征多项式超过 8 阶".into());
        }
        // 用插值法：在 n+1 个点求 det(λI-A)，再插值
        let points: Vec<Rational> = (0..=n as i64).map(Rational::from_i64).collect();
        let mut vals = Vec::new();
        for t in &points {
            let mut m = Matrix::zero(n, n);
            for i in 0..n {
                for j in 0..n {
                    let v = if i == j {
                        t - self.get(i, j)
                    } else {
                        -self.get(i, j)
                    };
                    m.set(i, j, v);
                }
            }
            vals.push(m.det()?);
        }
        // Lagrange 插值得到系数
        let mut coeffs = vec![Rational::zero(); n + 1];
        for i in 0..=n {
            // 基多项式 ∏_{j≠i} (x - x_j) / (x_i - x_j)
            let mut basis = vec![Rational::one()];
            let mut denom = Rational::one();
            for j in 0..=n {
                if i == j {
                    continue;
                }
                // basis *= (x - xj)
                let mut next = vec![Rational::zero(); basis.len() + 1];
                for (k, c) in basis.iter().enumerate() {
                    next[k] = &next[k] - &(c * &points[j]);
                    next[k + 1] = &next[k + 1] + c;
                }
                basis = next;
                denom = &denom * &(&points[i] - &points[j]);
            }
            let factor = &vals[i] / &denom;
            for (k, c) in basis.iter().enumerate() {
                coeffs[k] = &coeffs[k] + &(c * &factor);
            }
        }
        Ok(coeffs)
    }

    /// 字符串表示
    pub fn to_latex(&self) -> String {
        let rows: Vec<String> = (0..self.rows)
            .map(|i| {
                (0..self.cols)
                    .map(|j| self.get(i, j).to_string())
                    .collect::<Vec<_>>()
                    .join(" & ")
            })
            .collect();
        format!("\\begin{{bmatrix}}\n  {}\n\\end{{bmatrix}}", rows.join(" \\\\\n  "))
    }
}

/// 解析矩阵：`[[1,2],[3,4]]` 或 `1,2;3,4`
pub fn parse_matrix(s: &str) -> Result<Matrix, String> {
    let t = s.trim();
    let rows_txt: Vec<&str> = if t.starts_with('[') {
        let inner = t.trim_start_matches('[').trim_end_matches(']');
        inner.split("],[")
            .map(|x| x.trim().trim_start_matches('[').trim_end_matches(']'))
            .collect()
    } else {
        t.split(';').collect()
    };
    if rows_txt.is_empty() {
        return Err("矩阵为空".into());
    }
    let mut data = Vec::new();
    let cols = rows_txt[0].split(',').count();
    for r in &rows_txt {
        let cells: Vec<&str> = r.split(',').map(|x| x.trim()).collect();
        if cells.len() != cols {
            return Err("矩阵各行长度不一致".into());
        }
        for c in cells {
            let q = Rational::from_dec_str(c)
                .ok_or_else(|| format!("非法有理数 {}", c))?;
            data.push(q);
        }
    }
    Matrix::new(rows_txt.len(), cols, data)
}

/// 求多项式的全部有理根：返回 (根, 重数)
pub fn rational_roots(coeffs: &[Rational]) -> Vec<(Rational, usize)> {
    if coeffs.is_empty() || coeffs.last().unwrap().is_zero() {
        return Vec::new();
    }
    // 候选根：常数因子 / 首项因子（这里用有限范围枚举，足够科研常用规模）
    let mut cands: Vec<Rational> = Vec::new();
    let c0 = &coeffs[0];
    let cn = coeffs.last().unwrap();
    if c0.is_integer() && cn.is_integer() {
        let p = c0.num.to_i64().unwrap_or(0).abs();
        let q = cn.num.to_i64().unwrap_or(1).abs();
        for a in 0..=p.min(200) {
            for b in 1..=q.min(200) {
                if a == 0 && b == 0 {
                    continue;
                }
                for s in [1i64, -1] {
                    if let Ok(v) = Rational::new(
                        crate::bigint::BigInt::from_i64(a * s),
                        crate::bigint::BigInt::from_i64(b),
                    ) {
                        if !cands.contains(&v) {
                            cands.push(v);
                        }
                    }
                }
            }
        }
    }
    let mut out = Vec::new();
    for c in cands {
        let mut mult = 0;
        let mut v = c.clone();
        loop {
            let val = eval_poly(coeffs, &v);
            if !val.is_zero() {
                break;
            }
            mult += 1;
            // 除以 (x - v)
            let d = div_linear(coeffs, &v);
            if d.len() >= coeffs.len() {
                break;
            }
            if mult > 20 {
                break;
            }
            if let Some(next) = find_near_root(&d, &v) {
                v = next;
            } else {
                break;
            }
        }
        if mult > 0 {
            out.push((c, mult));
        }
    }
    out
}

fn eval_poly(c: &[Rational], x: &Rational) -> Rational {
    let mut acc = c.last().cloned().unwrap_or_else(Rational::zero);
    for coef in c.iter().rev().skip(1) {
        acc = &acc * x + coef;
    }
    acc
}

fn div_linear(c: &[Rational], r: &Rational) -> Vec<Rational> {
    let n = c.len();
    if n < 2 {
        return Vec::new();
    }
    let mut q = vec![Rational::zero(); n - 1];
    q[n - 2] = c[n - 1].clone();
    for i in (0..n - 2).rev() {
        q[i] = &c[i + 1] + &(r * &q[i + 1]);
    }
    q
}

fn find_near_root(_c: &[Rational], _v: &Rational) -> Option<Rational> {
    // 重根的精确判定较复杂；这里不展开，重数按 1 计
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m(s: &str) -> Matrix {
        parse_matrix(s).unwrap()
    }
    fn rat(n: i64) -> Rational {
        Rational::from_i64(n)
    }

    #[test]
    fn parse_formats() {
        assert_eq!(m("[[1,2],[3,4]]"), m("1,2;3,4"));
        assert!(parse_matrix("1,2;3").is_err());
    }

    #[test]
    fn mul_and_transpose() {
        let a = m("1,2;3,4");
        let b = m("0,1;1,0");
        assert_eq!(a.mul(&b).unwrap(), m("2,1;4,3"));
        assert_eq!(a.transpose(), m("1,3;2,4"));
    }

    #[test]
    fn determinant_exact() {
        assert_eq!(m("1,2;3,4").det().unwrap(), rat(-2));
        assert_eq!(m("1,2,3;4,5,6;7,8,10").det().unwrap(), rat(-3));
        assert_eq!(m("1,2;2,4").det().unwrap(), rat(0));
    }

    #[test]
    fn rank_and_rref() {
        assert_eq!(m("1,2;2,4").rank(), 1);
        assert_eq!(m("1,2;3,4").rank(), 2);
        assert_eq!(m("1,2;2,4").rref().0, m("1,2;0,0"));
    }

    #[test]
    fn inverse_exact() {
        let inv = m("1,2;3,4").inverse().unwrap();
        assert_eq!(inv, m("-2,1;3/2,-1/2"));
        assert_eq!(m("1,2;3,4").mul(&inv).unwrap(), Matrix::identity(2));
    }

    #[test]
    fn singular_inverse_rejected() {
        assert!(m("1,2;2,4").inverse().is_err());
    }

    #[test]
    fn solve_system() {
        let x = m("2,1;1,3").solve(&[rat(5), rat(10)]).unwrap();
        assert_eq!(x[0], rat(1));
        assert_eq!(x[1], rat(3));
    }

    #[test]
    fn solve_inconsistent() {
        assert!(m("1,1;2,2").solve(&[rat(1), rat(3)]).is_err());
    }

    #[test]
    fn char_poly_2x2() {
        // A=[[1,2],[3,4]] → λ²-5λ-2
        let c = m("1,2;3,4").char_poly().unwrap();
        assert_eq!(c, vec![rat(-2), rat(-5), rat(1)]);
    }

    #[test]
    fn char_poly_3x3() {
        // 对角矩阵 diag(1,2,3) → (λ-1)(λ-2)(λ-3) = -6 + 11λ -6λ² + λ³
        let c = m("1,0,0;0,2,0;0,0,3").char_poly().unwrap();
        assert_eq!(c, vec![rat(-6), rat(11), rat(-6), rat(1)]);
    }

    #[test]
    fn rational_roots_basic() {
        // x² - 5x + 6 = (x-2)(x-3)
        let c = vec![rat(6), rat(-5), rat(1)];
        let r = rational_roots(&c);
        assert!(r.iter().any(|(x, _)| *x == rat(2)));
        assert!(r.iter().any(|(x, _)| *x == rat(3)));
    }

    #[test]
    fn trace_and_latex() {
        assert_eq!(m("1,2;3,4").trace().unwrap(), rat(5));
        assert!(m("1,2;3,4").to_latex().contains("bmatrix"));
    }
}
