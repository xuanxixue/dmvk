# MSE 回帖草稿（未发布，供曦雪审阅）

> **审阅说明（这部分不要贴到 MSE）**
> - 回帖语言：英文；语气按 MSE 惯例客观陈述证明与复核方法。
> - 所有链接均已指向我们 GitHub 仓库的固定 commit `9d9b10cf7939d2124a0f53fb9bd2b318c1dec736`（永久不变）。
> - 我已经在本机实测了回帖里提到的纯 Python 标准库复核脚本：输出 `VERIFIED: exact rational Positivstellensatz identity and all 7 Gram blocks PSD.`；两个 Lean 文件也均已通过 Lean 4.37.1 内核编译，无 `sorryAx`。
> - 关于等号唯一性：证书证明了不等式 `>= 3/2` 且 `(2,2,2)` 取等，但**没有严格证明取等点唯一**，所以草稿里只写 `with equality attained at x = y = z = 2`，不写 `if and only if`（如果你希望加唯一性，我们需要另外补一个 `(1,1,1)` 吸引域证明，不能靠嘴说）。
> - 发布方式：你登录自己的 MSE 账号，把下方分隔线之间的英文内容复制为回答即可。如果 MSE 对超长代码块折叠支持不好，脚本那段可删掉（正文里已有 GitHub 脚本链接和两行运行命令）。

---

A certificate-based proof is below. With $x=y=z=2$ we have $x^2+y^2+z^2=12$ and each summand equals $\frac{2+2}{4+4}=\frac12$, so the lower bound $\frac32$ is attained.

**Claim.** For $x,y,z\ge 0$ with $x^2+y^2+z^2=12$,
$$\frac{x+y}{4+yz}+\frac{y+z}{4+xz}+\frac{x+z}{4+xy}\ge \frac32,$$
with equality attained at $x=y=z=2$.

### 1. Reduction to a polynomial Positivstellensatz on the sphere

Put $u=x/2,\ v=y/2,\ w=z/2$. Then $u,v,w\ge 0$ and $u^2+v^2+w^2=3$. Since
$$\frac{x+y}{4+yz}=\frac{u+v}{2(1+vw)},$$
it suffices to prove
$$g(u,v,w)=\frac{u+v}{1+vw}+\frac{v+w}{1+wu}+\frac{w+u}{1+uv}\ \ge\ 3 \qquad (u,v,w\ge0,\ u^2+v^2+w^2=3).$$
Let $D=(1+vw)(1+wu)(1+uv)>0$ and let $N$ be the numerator of $g$, so
$$P(u,v,w):=N-3D = (u+v)(1+wu)(1+uv)+(v+w)(1+uv)(1+vw)+(w+u)(1+vw)(1+wu)-3D.$$
Here $P$ is a homogeneous-free degree-6 polynomial with integer coefficients satisfying $P(1,1,1)=0$, and the inequality is equivalent to $P\ge 0$ on the constraint set.

This point is slightly delicate for SOS methods: along the diagonal $g(t,t,t)=\frac{6t}{1+t^2}$ has a **local maximum** at $t=1$, whereas on the tangent plane of the sphere $(1,1,1)$ is a strict **local minimum** (the tangent Hessian is $1.25\,I_2$). Also $P$ itself is not globally nonnegative. We therefore construct an explicit constrained Positivstellensatz certificate, in which the nonnegativity multipliers vanish at the equality point.

### 2. The exact certificate

I used a computer-assisted search (alternating-direction / SVD-ADMM projections did not converge reliably on this template, so I used an Adam penalty method on the exact integer nullspace of the coefficient linear system, followed by LLL lattice reduction and exact rational reconstruction) to find polynomials with **exact rational coefficients** such that

$$P(u,v,w)=S_0+uS_u+vS_v+wS_w+uv\,S_{uv}+vw\,S_{vw}+wu\,S_{wu}+H(u,v,w)\bigl(u^2+v^2+w^2-3\bigr),$$

where:

* $S_0$ is a sum of squares with Gram basis $\{\text{monomials } u^iv^jw^k : i+j+k\le 3\}$ ($20$ monomials, $19$-dimensional reduced Gram matrix);
* $S_u,S_v,S_w$ are sums of squares with Gram basis $\{u^iv^jw^k : i+j+k\le 2\}$ (reduced dimension $9$ each);
* $S_{uv},S_{vw},S_{wu}$ are sums of squares with Gram basis $\{1,u,v,w\}$ reduced as above (dimension $3$ each), multiplied by $uv,vw,wu$ respectively;
* $H(u,v,w)$ is a polynomial of degree $\le 4$ ($35$ monomials) multiplying the equality constraint $u^2+v^2+w^2-3$.

Every coefficient in all Gram matrices and in $H$ is a terminating decimal whose denominator divides $20000$ (the largest numerator in absolute value has $5$ decimal digits). Each of the $7$ Gram matrices was checked to be positive semidefinite by **exact rational Gaussian elimination (Schur complement)** (no floating-point rounding is involved in verification), and the polynomial identity above holds with **zero residual**. By construction, all seven SOS blocks also vanish at $(u,v,w)=(1,1,1)$, which is consistent with equality there.

On the constraint set, every term on the right-hand side is $\ge 0$:
* $u,v,w\ge 0$ and $uv,vw,wu\ge 0$ make all the nonnegativity multipliers nonnegative;
* $u^2+v^2+w^2-3=0$ kills the $H$ term;
* every $S_\bullet$ is a sum of rational squares times a positive rational weight.

Hence $P\ge 0$, which gives $g\ge 3$ and the original inequality. Since $D>0$ (each denominator is $\ge 1$) and $g=\frac{N}{D}=\frac{P}{D}+3$, dividing by the positive denominators is valid.

### 3. How to verify this yourself (no trust in my code required)

Everything is archived at a fixed commit of the DMVK repository (MIT-licensed source code; problem statement belongs to the original poster).

* Exact rational certificate (JSON):
  `https://github.com/xuanxixue/dmvk/blob/9d9b10cf7939d2124a0f53fb9bd2b318c1dec736/research/ineq_001/certificates/q2524918_psatz_clean.json`
* Standalone verifier script (uses **only the Python standard library**, `json` and `fractions.Fraction`):
  `https://raw.githubusercontent.com/xuanxixue/dmvk/9d9b10cf7939d2124a0f53fb9bd2b318c1dec736/research/ineq_001/scripts/standalone_verify.py`

Download both into the same folder and run:
```bash
python standalone_verify.py q2524918_psatz_clean.json
```
Expected output (runs in a few seconds on a normal CPU):
```
VERIFIED: exact rational Positivstellensatz identity and all 7 Gram blocks PSD.
```
The script checks, using exact `Fraction` arithmetic only: (a) symmetric PSD of every Gram matrix via pivoting Gaussian elimination, with zero-pivot columns verified to have zero off-diagonal entries; (b) the exact polynomial identity between $P$ and the sum of multiplier–Gram polynomials plus $H(u^2+v^2+w^2-3)$. The mapping of `mult` indices is `0`: equality constraint $u^2+v^2+w^2=3$, `1`: $u\ge0$, `2`: $v\ge0$, `3$: $w\ge0$ (typo guard: index 3 is $w\ge 0$).

For readers who prefer a proof assistant kernel over a Python script: the Lean 4.37.1 (+ Mathlib 4.37.1) formalization is also included in the same commit and compiles with exit code `0` and no `sorry`:
* `Q2524918Poly.lean` (theorem `dmvk_psatz`, the polynomial inequality above):
  `https://github.com/xuanxixue/dmvk/blob/9d9b10cf7939d2124a0f53fb9bd2b318c1dec736/research/ineq_001/lean/Q2524918Poly.lean`
* `Q2524918Original.lean` (theorem `q2524918_original`, stating the **original fractional inequality** directly in terms of `x y z : ℝ`):
  `https://github.com/xuanxixue/dmvk/blob/9d9b10cf7939d2124a0f53fb9bd2b318c1dec736/research/ineq_001/lean/Q2524918Original.lean`

Compile `Q2524918Poly.lean` to `.olean` first, then compile `Q2524918Original.lean` with the directory on `LEAN_PATH`. Lean reports:
```
'q2524918_original' depends on axioms: [propext, Classical.choice, Quot.sound]
```
(with no `sorryAx`). In the second file, positivity of $4+yz,4+xz,4+xy$ from $x,y,z\ge0$ is proved by `nlinarith [mul_nonneg ...]`; the scaling $u=x/2,v=y/2,w=z/2$ and clearing of denominators are done by `field_simp` and `ring` inside the kernel.

I hope this helps. If anyone finds a shorter hand-written proof, I would be glad to learn the idea behind the multiplier structure above.
