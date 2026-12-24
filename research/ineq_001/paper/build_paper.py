import os, re, json, subprocess, html, shutil

OUT = "D:/科研验证手段/dmvk/research/ineq_001/paper"
ASSETS = os.path.join(OUT, "assets")
os.makedirs(ASSETS, exist_ok=True)
KD = "D:/dmvktools/katex_pkg/package/dist"
shutil.copy(os.path.join(KD, "katex.min.css"), os.path.join(ASSETS, "katex.min.css"))
if not os.path.exists(os.path.join(ASSETS, "fonts")):
    shutil.copytree(os.path.join(KD, "fonts"), os.path.join(ASSETS, "fonts"))

GH_COMMIT = "9d9b10cf7939d2124a0f53fb9bd2b318c1dec736"
GH_BASE = f"https://github.com/xuanxixue/dmvk/blob/{GH_COMMIT}"
GH_RAW = f"https://raw.githubusercontent.com/xuanxixue/dmvk/{GH_COMMIT}"

P_LATEX = r"-3u^{2}v^{2}w^{2} + u^{3}vw + u^{2}v^{2}w + u^{2}vw^{2} + uv^{3}w + uv^{2}w^{2} + uvw^{3} - 3u^{2}vw - 3uv^{2}w - 3uvw^{2} + u^{2}v + 2u^{2}w + 2uv^{2} + 3uvw + uw^{2} + v^{2}w + 2vw^{2} - 3uv - 3uw - 3vw + 2u + 2v + 2w - 3"

# Block list: each block has common structure and optional (zh, en) fields.
# Strings in text use $...$ for inline LaTeX; math blocks hold raw LaTeX in "tex".
B = []
def h1(zh, en, anchor): B.append({"t": "h1", "zh": zh, "en": en, "anchor": anchor})
def h2(zh, en): B.append({"t": "h2", "zh": zh, "en": en})
def p(zh, en): B.append({"t": "p", "zh": zh, "en": en})
def math(num, tex): B.append({"t": "math", "num": num, "tex": tex})
def thm(kind_zh, kind_en, num, title_zh, title_en, body_zh, body_en):
    B.append({"t": "thm", "kzh": kind_zh, "ken": kind_en, "num": num, "tzh": title_zh, "ten": title_en, "bzh": body_zh, "ben": body_en})
def table(cap_zh, cap_en, headers, rows, widths=None):
    B.append({"t": "table", "czh": cap_zh, "cen": cap_en, "headers": headers, "rows": rows, "widths": widths})
def code(txt): B.append({"t": "code", "txt": txt})
def flow(steps): B.append({"t": "flow", "steps": steps})
def refs(items): B.append({"t": "refs", "items": items})

# ---------------- Title / Abstract ----------------
B.append({"t": "title",
    "zh": "一道悬置九年循环不等式的精确 Positivstellensatz 证书与 Lean 4 形式化证明——兼论 DMVK 验证内核的专项能力升级",
    "en": "An Exact Positivstellensatz Certificate and a Lean 4 Formal Proof of an Open Cyclic Inequality: A Case Study of Capability-Driven Upgrades to the DMVK Verification Kernel"})
B.append({"t": "author",
    "zh": ["Yue Zhang",
           "南京绮梦星绘科技有限公司（Nanjing Qimeng Xinghui Technology Co., Ltd.）",
           "Email: zy457689023@outlook.com",
           "https://xuanxixue-aether.app.workbuddy.host/index.html",
           "2026 年 12 月"],
    "en": ["Yue Zhang",
           "Nanjing Qimeng Xinghui Technology Co., Ltd.",
           "Email: zy457689023@outlook.com",
           "https://xuanxixue-aether.app.workbuddy.host/index.html",
           "December 2026"]})
B.append({"t": "abstract",
    "zh": "本文给出一道在 Math Stack Exchange 上自 2017 年 11 月提出后长期无正式回答的循环不等式（问题 Q2524918）的严格证明：对非负实数 $x,y,z$ 满足 $x^2+y^2+z^2=12$，证明 $\\sum_{\\mathrm{cyc}}(x+y)/(4+yz)\\ge 3/2$。证明采用带约束的 Positivstellensatz 证书：将原式归一化到球面第一卦限 $u^2+v^2+w^2=3,\\ u,v,w\\ge 0$，通过差基二次型参数化编码取等点 $(1,1,1)$ 处的互补松弛条件，利用整数零空间上的 Adam 特征值惩罚搜索与 LLL 格基约化后的统一十进制分母有理化，得到分母均整除 $20000$ 的精确有理 Gram 矩阵与乘子多项式。我们同步对自研验证内核 DMVK 进行了专项升级，新增多乘子块 Positivstellensatz 精确有理复核与 Lean 源码导出模块，并修复了 Windows 环境下 Mathlib 全量导入映射失败导致的静默降级。该不等式随后经由三条相互独立的途径确认：DMVK 精确有理 Schur 补复核（CERTIFIED）、Lean 4.37.1 内核对通分多项式形式及原始分式形式的独立编译验证（公理仅为 propext、Classical.choice、Quot.sound，不含 sorryAx），以及仅依赖 Python 标准库 fractions.Fraction 的独立脚本复核。全文公开证书、源码与固定 commit 永久链接，并如实讨论方法局限与非首发边界。",
    "en": "We present a rigorous proof of a cyclic inequality on Math Stack Exchange (problem Q2524918) that had received no formal answer since its posting in November 2017: for nonnegative reals $x,y,z$ with $x^2+y^2+z^2=12$, we prove $\\sum_{\\mathrm{cyc}}(x+y)/(4+yz)\\ge 3/2$. The proof is carried by a constrained Positivstellensatz certificate. After normalizing to the first octant of the sphere $u^2+v^2+w^2=3,\\ u,v,w\\ge 0$, we encode the complementary-slackness condition at the equality point $(1,1,1)$ through a difference-basis quadratic parameterization. Using an Adam eigenvalue-penalty search on an exact integer nullspace basis followed by LLL lattice reduction and rational reconstruction with a common terminating-decimal denominator, we obtain exact rational Gram matrices and multiplier polynomials whose denominators all divide $20000$. Alongside the mathematical proof, we upgrade our verification kernel DMVK with a multi-block Positivstellensatz exact rational verifier and Lean source exporter, and fix a silent fallback to core Lean tactics caused by failed full Mathlib .olean mapping on Windows. The inequality is then confirmed through three mutually independent channels: exact rational Schur-complement verification by DMVK (CERTIFIED), independent Lean 4.37.1 kernel compilation of both the cleared-denominator polynomial form and the original fractional statement (relying only on propext, Classical.choice, Quot.sound, with no sorryAx), and a standalone verifier script using only the Python standard library fractions.Fraction. All certificates, sources, and pinned commit permalinks are made public, and we explicitly discuss limitations and provenance boundaries.",
})
B.append({"t": "keywords",
    "zh": "关键词：Positivstellensatz；平方和（SOS）；循环不等式；半正定规划；LLL 格基约化；Lean 4；形式化验证；Mathlib",
    "en": "Keywords: Positivstellensatz; sum of squares (SOS); cyclic inequality; semidefinite programming; LLL lattice reduction; Lean 4; formal verification; Mathlib"})

# ---------------- Section 1 ----------------
h1("1. 引言与来源核实", "1. Introduction and Source Verification", "sec1")
p("数学不等式中，对称或循环有理分式结构在带紧约束（如定球面、定单纯形）时，往往同时包含局部极小、边界极小与鞍点型驻点，传统换元与均值技巧难以闭合。证明辅助工具（Lean、Isabelle、Coq）虽然能保证逻辑严密，但直接让通用策略（如 nlinarith）发现高阶平方和证书并不现实；而半正定规划（SDP）求解器给出的数值解又带有浮点误差，不能单独构成严格证明。连接两者的桥梁是可精确复核的 Positivstellensatz 证书：数值优化只负责「寻找」，有理算术与证明助手内核负责「判定」。",
  "For cyclic rational inequalities under compact constraints (such as a fixed sphere or simplex), local minima, boundary minima, and saddle-type stationary points coexist, so classical substitution and mean-value arguments often fail to close. Interactive theorem provers (Lean, Isabelle, Coq) guarantee logical soundness, but general-purpose tactics (e.g., nlinarith) rarely discover higher-degree sum-of-squares certificates unaided. Conversely, floating-point semidefinite programming (SDP) solutions are numerical approximations and cannot by themselves constitute rigorous proofs. Constrained Positivstellensatz certificates bridge this gap: numerical optimization only searches, while exact rational arithmetic and proof-assistant kernels decide.")
p("本文研究的问题来自 Math Stack Exchange（以下简称 MSE），其精确原文与状态于 2026 年 12 月 25 日通过 Stack Exchange 官方 API v2.3 核实（端点 /questions/2524918 与 /questions/2524918/answers），结果汇总于表 1。候选题最初由公开数据集 InequalityBench-Unified（条目 INEQ-007746，字段 truth_status 标记为 open，许可 CC-BY-NC-4.0）筛出，我们再用官方 API 交叉核实了原帖状态。",
  "The problem studied here originates from Math Stack Exchange (MSE). Its exact text and status were verified on December 25, 2026 through the official Stack Exchange API v2.3 (endpoints /questions/2524918 and /questions/2524918/answers), summarized in Table 1. The candidate was initially screened from the public dataset InequalityBench-Unified (entry INEQ-007746, field truth_status marked as open, licensed under CC-BY-NC-4.0), and we cross-checked the original post via the official API.")
table("表 1　MSE 原题与公开状态核实（来源：Stack Exchange 官方 API v2.3）",
      "Table 1. Original MSE problem metadata and public status (source: official Stack Exchange API v2.3)",
      [("字段", "Field"), ("取值", "Value"), ("说明", "Note")],
      [
          [("问题编号", "Question ID"), "2524918", "https://math.stackexchange.com/q/2524918"],
          [("标题", "Title"), "Prove this inequality $\\sum_{cyc}\\frac{x+y}{4+yz}\\ge \\frac{3}{2}$", ("英文原题标题", "Original English title")],
          [("提问时间戳 creation_date", "creation_date"), "1510936245", ("2017-11-17（UTC）", "November 17, 2017 (UTC)")],
          [("回答数 answer_count", "answer_count"), "0", ("API answers 端点返回空数组", "answers endpoint returned []")],
          [("已解答标记 is_answered", "is_answered"), "false", ("布尔字段为 false", "Boolean flag false")],
          [("标签 tags", "tags"), "inequality", ("不等式标签", "Inequality tag")],
      ])
B.append({"t": "eqnote",
    "zh": "原题陈述：设 $x,y,z$ 为非负实数且 $x^2+y^2+z^2=12$，证明 $\\dfrac{x+y}{4+yz}+\\dfrac{y+z}{4+xz}+\\dfrac{x+z}{4+xy}\\ge \\dfrac{3}{2}$。",
    "en": "Original statement: Let $x,y,z$ be nonnegative real numbers with $x^2+y^2+z^2=12$. Prove that $\\dfrac{x+y}{4+yz}+\\dfrac{y+z}{4+xz}+\\dfrac{x+z}{4+xy}\\ge \\dfrac{3}{2}$."})
p("需要如实声明两点边界。第一，MSE 回答数为 0 只说明「在该公开帖子下截至核实时刻无正式回答」，不排除原作者或他人在私下、其他未索引社区或出版物中给出过证明；本文主张的是公开可独立核验的机器证明，并在第 7 节说明学术发布边界。第二，本文证明不等式本身并确认 $(2,2,2)$ 处取等（原式三项均为 $(2+2)/(4+4)=1/2$，总和 $3/2$），但未在本文机器证书中证明取等点的全局唯一性，因此不对「当且仅当」作严格断言。",
  "Two provenance boundaries must be stated honestly. First, an answer count of zero on MSE only implies that no formal answer exists under that public post as of verification; it cannot rule out unpublished proofs, proofs in unindexed forums, or private communications. We claim a publicly inspectable machine proof, and discuss publication etiquette in Section 7. Second, our machine certificate proves the inequality and confirms equality at $(2,2,2)$ (each of the three summands equals $(2+2)/(4+4)=1/2$, summing to $3/2$), but does not formally prove global uniqueness of the equality point; accordingly, we do not assert an if-and-only-if equality characterization.")
p("本文的第二项贡献源于一个工程原则：当辅助验证工具无法承接当前任务时，应当升级工具本身，而不是降低数学标准去迎合工具。DMVK（Deterministic Mathematical Verification Kernel）此前仅支持无约束普通多项式的单 Gram 矩阵 SOS 证书复核（sos-check），既无法验证带「球面等式 + 象限非负」约束的多乘子 Positivstellensatz 证书，也无法把外部算出的多块 Gram 证书转换为 Lean 内核可独立核对的证明。为此我们对 DMVK 做了专项扩展（新增 800 行 psatz.rs 模块及 CLI 命令 psatz-check、psatz-lean，并升级 Lean/Mathlib 接口），同时用新功能完成了本题的闭环验证。",
  "Our second contribution stems from an engineering principle: when an auxiliary verification tool cannot handle the target task, upgrade the tool rather than lowering mathematical standards to fit it. DMVK (Deterministic Mathematical Verification Kernel) previously supported only single-Gram sum-of-squares certificate verification for unconstrained ordinary polynomials (sos-check). It could neither verify multi-multiplier Positivstellensatz certificates with sphere-equality and orthant-nonnegativity constraints, nor translate externally computed multi-block Gram certificates into Lean kernel-checkable proofs. We therefore upgraded DMVK specifically (adding an 800-line psatz.rs module, CLI commands psatz-check and psatz-lean, and upgraded Lean/Mathlib bindings), and used the upgraded tool to complete the verification loop of this problem.")

# ---------------- Section 2 ----------------
h1("2. 数学归一化与局部几何结构", "2. Mathematical Reduction and Local Geometry", "sec2")
thm("命题", "Proposition", "2.1", "球面归一化等价", "Equivalence to the Sphere Normalization",
    "设 $u=x/2,\\ v=y/2,\\ w=z/2$。则原命题等价于：对满足 $u^2+v^2+w^2=3$ 且 $u,v,w\\ge 0$ 的实数 $u,v,w$，有 $g(u,v,w)\\ge 3$，其中\n$$g(u,v,w)=\\frac{u+v}{1+vw}+\\frac{v+w}{1+wu}+\\frac{w+u}{1+uv}.$$",
    "With $u=x/2,\\ v=y/2,\\ w=z/2$, the original statement is equivalent to: for all reals $u,v,w$ satisfying $u^2+v^2+w^2=3$ and $u,v,w\\ge 0$, we have $g(u,v,w)\\ge 3$, where\n$$g(u,v,w)=\\frac{u+v}{1+vw}+\\frac{v+w}{1+wu}+\\frac{w+u}{1+uv}.$$")
B.append({"t": "proof",
    "zh": "证明：由 $x=2u$ 等代入得 $x^2+y^2+z^2=4(u^2+v^2+w^2)=12$，即 $u^2+v^2+w^2=3$；非负性由 $x,y,z\\ge0$ 等价传递。又\n$$\\frac{x+y}{4+yz}=\\frac{2u+2v}{4+4vw}=\\frac12\\cdot\\frac{u+v}{1+vw},$$\n三项同理相加，原式左边即为 $\\tfrac12 g(u,v,w)$，故原不等式 $\\mathrm{LHS}\\ge \\tfrac32$ 等价于 $g\\ge 3$。同理第三项原题写为 $(x+z)/(4+xy)$，由加法交换律与 $(z+x)/(4+xz)$ 循环序一致。□",
    "en": "Proof: Substituting $x=2u$, etc., gives $x^2+y^2+z^2=4(u^2+v^2+w^2)=12$, i.e., $u^2+v^2+w^2=3$, and nonnegativity transfers equivalently. Moreover,\n$$\\frac{x+y}{4+yz}=\\frac{2u+2v}{4+4vw}=\\frac12\\cdot\\frac{u+v}{1+vw},$$\nso summing the three analogous terms gives $\\mathrm{LHS}=\\tfrac12 g(u,v,w)$, hence $\\mathrm{LHS}\\ge \\tfrac32$ is equivalent to $g\\ge 3$. The third summand in the original post is written $(x+z)/(4+xy)$, which coincides with the cyclic term by commutativity of addition. □"})
p("记 $D=(1+vw)(1+wu)(1+uv)$。在约束集 $u,v,w\\ge0$ 上恒有 $D\\ge 1>0$，因此 $g(u,v,w)=N/D$（其中 $N$ 为通分分子），不等式 $g\\ge3$ 等价于 6 次整系数多项式 $P(u,v,w)=N-3D\\ge0$。$P$ 共有 24 个非零项，其精确展开式为（此式亦在 Lean 中以环多项式逐项核对）：",
  "Let $D=(1+vw)(1+wu)(1+uv)$. On the constraint set $u,v,w\\ge0$, we always have $D\\ge1>0$, so $g(u,v,w)=N/D$ where $N$ is the common numerator. Thus $g\\ge3$ is equivalent to $P(u,v,w)=N-3D\\ge0$, a degree-6 polynomial with integer coefficients and 24 nonzero terms. Its exact expansion is (also checked term by term in the Lean kernel):")
P_PARTS = [
    r"-3u^{2}v^{2}w^{2} + u^{3}vw + u^{2}v^{2}w + u^{2}vw^{2} + uv^{3}w + uv^{2}w^{2} + uvw^{3}",
    r"- 3u^{2}vw - 3uv^{2}w - 3uvw^{2} + u^{2}v + 2u^{2}w + 2uv^{2} + 3uvw + uw^{2}",
    r"+ v^{2}w + 2vw^{2} - 3uv - 3uw - 3vw + 2u + 2v + 2w - 3",
]
math("2.1", r"\begin{aligned} P(u,v,w)={}&" + P_PARTS[0] + r" \\[4pt] &{}" + P_PARTS[1] + r" \\[4pt] &{}" + P_PARTS[2] + r"\end{aligned}")
p("直接代入 $(u,v,w)=(1,1,1)$ 得 $P(1,1,1)=0$（精确整数 $0$，所有单项式之和完全抵消；后文差基构造亦保证各非负乘子项在该点逐项为 $0$）。更重要的是，$P$ 并不是全局非负多项式。",
  "Direct substitution of $(u,v,w)=(1,1,1)$ gives $P(1,1,1)=0$ exactly (the monomials cancel, and the difference-basis construction also forces every nonnegative summand to vanish there). Crucially, $P$ is not a globally nonnegative polynomial.")
thm("命题", "Proposition", "2.2", "非全局非负性与鞍点几何（解释为何必须带约束）", "Failure of Global Nonnegativity and Saddle Geometry",
    "(i) $P$ 在 $\\mathbb{R}^3$ 上变号，因而不是平方和（SOS）多项式；(ii) 点 $(1,1,1)$ 是 $g$ 在 $\\mathbb{R}^3$ 中的非退化鞍点：梯度为零，海森矩阵的特征值为 $-1$（代数重数 1）和 $5/4$（代数重数 2）；(iii) 在球面约束 $u^2+v^2+w^2=3$ 下，$(1,1,1)$ 是严格局部极小点，切平面海森矩阵为 $\\frac54 I_2$。",
    "(i) $P$ changes sign on $\\mathbb{R}^3$ and is therefore not a sum-of-squares (SOS) polynomial. (ii) The point $(1,1,1)$ is a nondegenerate saddle point of $g$ on $\\mathbb{R}^3$: its gradient vanishes and the eigenvalues of its Hessian are $-1$ (multiplicity 1) and $5/4$ (multiplicity 2). (iii) Under the sphere constraint $u^2+v^2+w^2=3$, the point $(1,1,1)$ is a strict local minimum, with tangent Hessian $\\frac54 I_2$.")
p("精确论证如下：(i) 取球外点 $(u,v,w)=(1/10,0,0)$，此时 $g(1/10,0,0)=1/5$、$D=1$，代入式 (2.1) 得精确有理值 $P(1/10,0,0)=N-3D=1/5-3=-14/5<0$。任何实系数平方和 $\\sum q_k^2$ 在 $\\mathbb{R}^3$ 上处处非负，故 $P$ 不可能是无约束 SOS。这解释了为什么早期尝试「常数 $\\lambda$ 加球约束」的裸 SOS 模板必然失败。",
  "The exact arguments are as follows: (i) At the off-sphere point $(u,v,w)=(1/10,0,0)$, we have $g(1/10,0,0)=1/5$ and $D=1$, so substituting into (2.1) yields the exact rational value $P(1/10,0,0)=N-3D=1/5-3=-14/5<0$. Any sum of squared real polynomials is everywhere nonnegative on $\\mathbb{R}^3$, so $P$ cannot be an unconstrained SOS. This explains why bare-SOS templates (adding only a constant $\\lambda$ and a sphere constraint) failed at the outset.")
p("(ii) 用 SymPy 对 $g$ 作精确符号微分：在 $(1,1,1)$ 处 $\\nabla g=(0,0,0)$，全空间海森矩阵为\n$$\\nabla^2 g(1,1,1)=\\begin{pmatrix}1/2 & -3/4 & -3/4\\\\ -3/4 & 1/2 & -3/4\\\\ -3/4 & -3/4 & 1/2\\end{pmatrix},$$\n其特征向量为径向 $(1,1,1)$（对应特征值 $-1$）和两个正交切向（对应特征值 $5/4$，重数 2）。沿对角线代入也有 $g(t,t,t)=6t/(1+t^2)$，一阶导 $6(1-t^2)/(1+t^2)^2$ 在 $t=1$ 为 0，二阶导 $g''_{tt}(1)=-3$（单位径向方向二阶导为 $-3/3=-1$），印证径向是局部极大。",
  "(ii) Exact symbolic differentiation of $g$ in SymPy gives $\\nabla g(1,1,1)=(0,0,0)$ and full-space Hessian\n$$\\nabla^2 g(1,1,1)=\\begin{pmatrix}1/2 & -3/4 & -3/4\\\\ -3/4 & 1/2 & -3/4\\\\ -3/4 & -3/4 & 1/2\\end{pmatrix},$$\nwhose eigenvectors are the radial direction $(1,1,1)$ (eigenvalue $-1$) and two orthogonal tangential directions (eigenvalue $5/4$ with multiplicity $2$). Along the diagonal, $g(t,t,t)=6t/(1+t^2)$ has derivative $6(1-t^2)/(1+t^2)^2$, vanishing at $t=1$, with second derivative $g''_{tt}(1)=-3$ (unit radial curvature $-3/3=-1$), confirming a local maximum along the radial ray.")
p("(iii) 球面约束梯度为 $(2,2,2)$，由对称性拉格朗日乘子 $\\lambda$ 满足 $\\nabla g=\\lambda\\cdot(2,2,2)$，得 $\\lambda=0$。因此球面拉格朗日函数 $\\mathcal{L}=g-\\lambda(u^2+v^2+w^2-3)$ 的海森矩阵就等于 $\\nabla^2 g(1,1,1)$。取切平面标准正交基 $e_1=(1,-1,0)/\\sqrt2$、$e_2=(1,1,-2)/\\sqrt6$，直接计算矩阵元素得精确切向海森\n$$H_{\\mathrm{tan}}=\\begin{pmatrix}e_1^{\\top}\\nabla^2 g\\, e_1 & e_1^{\\top}\\nabla^2 g\\, e_2\\\\ e_2^{\\top}\\nabla^2 g\\, e_1 & e_2^{\\top}\\nabla^2 g\\, e_2\\end{pmatrix}=\\begin{pmatrix}5/4 & 0\\\\ 0 & 5/4\\end{pmatrix}=\\frac54 I_2,$$\n严格正定，故 $(1,1,1)$ 在球面上是稳定局部极小点。这种「无约束鞍点、约束极小」的混合曲率结构，使得任何忽略等式约束几何的多项式非负性近似都会额外承担径向的负曲率负担。",
  "(iii) The sphere constraint has gradient $(2,2,2)$; by symmetry $\\nabla g=\\lambda(2,2,2)$ gives Lagrange multiplier $\\lambda=0$. Hence the Lagrangian $\\mathcal{L}=g-\\lambda(u^2+v^2+w^2-3)$ has the same Hessian as $\\nabla^2 g(1,1,1)$. Using the orthonormal tangent basis $e_1=(1,-1,0)/\\sqrt2$ and $e_2=(1,1,-2)/\\sqrt6$, direct matrix computation gives the exact tangent Hessian\n$$H_{\\mathrm{tan}}=\\begin{pmatrix}e_1^{\\top}\\nabla^2 g\\, e_1 & e_1^{\\top}\\nabla^2 g\\, e_2\\\\ e_2^{\\top}\\nabla^2 g\\, e_1 & e_2^{\\top}\\nabla^2 g\\, e_2\\end{pmatrix}=\\begin{pmatrix}5/4 & 0\\\\ 0 & 5/4\\end{pmatrix}=\\frac54 I_2,$$\nwhich is strictly positive definite, confirming a strict local minimum on the sphere. This mixed curvature (unconstrained saddle, constrained minimum) means any relaxation ignoring the equality constraint must also absorb negative radial curvature.")

# ---------------- Section 3 ----------------
h1("3. 取等点乘子归零的 Positivstellensatz 模板", "3. Positivstellensatz Template with Multipliers Vanishing at Equality", "sec3")
p("对紧半代数集 $K=\\{(u,v,w)\\in\\mathbb{R}^3: u^2+v^2+w^2=3,\\ u,v,w\\ge0\\}$，Schmüdgen 与 Putinar 型 Positivstellensatz 指出：若多项式在 $K$ 上严格为正（或在紧半代数集标准表示下的适当非严格条件下），则存在 SOS 乘子与等式乘子给出非负分解。由于本题在 $(1,1,1)$ 处目标值为 $0$（非严格正），直接把非负乘子写成任意平方和往往只能逼近而不能精确取等；解决这一瓶颈的关键是显式编码互补松弛条件。",
  "For the compact semialgebraic set $K=\\{(u,v,w)\\in\\mathbb{R}^3: u^2+v^2+w^2=3,\\ u,v,w\\ge0\\}$, Schmüdgen- and Putinar-type Positivstellensatze guarantee representations in terms of sum-of-squares and equality multipliers under positivity conditions on $K$. Here the objective vanishes at $(1,1,1)$ (non-strict inequality), so arbitrary SOS multipliers often yield only approximate feasibility. The key to exact tightness is encoding the complementary-slackness condition directly into the template basis.")
thm("定义", "Definition", "3.1", "差基二次型参数化", "Difference-Basis Quadratic Parameterization",
    "设普通单项式基为 $\\mathcal{M}=\\{m_0,m_1,\\dots,m_{n-1}\\}$ 且常数项 $m_0=1$。定义差基 $\\tilde m_i=m_i-m_0$（$i=1,\\dots,n-1$），并以约化对称矩阵 $Q\\in\\mathbb{R}^{(n-1)\\times(n-1)}$ 参数化平方和\n$$S(u,v,w)=\\sum_{i,j=1}^{n-1} Q_{ij}\\,\\tilde m_i\\tilde m_j.$$",
    "Let the ordinary monomial basis be $\\mathcal{M}=\\{m_0,m_1,\\dots,m_{n-1}\\}$ with constant $m_0=1$, and define the difference basis $\\tilde m_i=m_i-m_0$ for $i=1,\\dots,n-1$. Parameterize the sum of squares by a reduced symmetric matrix $Q\\in\\mathbb{R}^{(n-1)\\times(n-1)}$ as\n$$S(u,v,w)=\\sum_{i,j=1}^{n-1} Q_{ij}\\,\\tilde m_i\\tilde m_j.$$")
p("差基有两个决定性优点。第一，每个差单项式 $\\tilde m_i$ 在 $(1,1,1)$ 处的取值均为 $1-1=0$，因此只要 $Q$ 半正定（等价于 $\\sum_{i,j}Q_{ij}(e_i-e_0)(e_j-e_0)$ 为 SOS），无论 $Q$ 取何值都自动满足 $S(1,1,1)=0$——互补松弛的非线性零点约束被转化为纯线性基变换，不占用求解器的非线性约束预算。第二，它把「在零点处平坦」的多项式集合参数化为普通线性子空间，使后续线性方程组保持整数系数。",
  "The difference basis offers two decisive advantages. First, every difference monomial $\\tilde m_i$ evaluates to $1-1=0$ at $(1,1,1)$; consequently, whenever $Q$ is positive semidefinite, $S(1,1,1)=0$ holds identically for any choice of $Q$. The nonlinear vanishing condition of complementary slackness is thereby converted into a linear basis change that consumes no nonlinear constraint budget. Second, it parameterizes polynomials flat at the equality point as an ordinary linear subspace, keeping the subsequent linear system integer-valued.")
p("在导出给外部验证器时，差基通过合同变换吸收回普通 Gram 矩阵。记基变换矩阵 $T$（形状 $n\\times(n-1)$）的第 $c$ 列满足 $T_{0,c}=-1$、$T_{c+1,c}=1$（其余为 0），则普通基坐标下的 Gram 矩阵为\n$$G=T Q T^{\\top},\\qquad S(u,v,w)=\\mathbf{v}_{\\mathcal M}(u,v,w)^{\\top} G\\,\\mathbf{v}_{\\mathcal M}(u,v,w),$$\n其中 $\\mathbf{v}_{\\mathcal M}$ 为普通单项式列向量。导出到 JSON 证书中的正是 $G$（普通基、普通对称矩阵），验证器无需理解差基，只需执行标准的 $v^\\top G v$ 多项式展开与 PSD 检验。",
  "When exporting to an external verifier, the difference basis is absorbed into an ordinary Gram matrix via congruence. Let the basis-change matrix $T$ ($n\\times(n-1)$) have column $c$ given by $T_{0,c}=-1$, $T_{c+1,c}=1$, and zeros elsewhere. The ordinary-basis Gram matrix is\n$$G=T Q T^{\\top},\\qquad S(u,v,w)=\\mathbf{v}_{\\mathcal M}(u,v,w)^{\\top} G\\,\\mathbf{v}_{\\mathcal M}(u,v,w),$$\nwhere $\\mathbf{v}_{\\mathcal M}$ is the column vector of ordinary monomials. The exported JSON certificate stores $G$ (ordinary basis, ordinary symmetric matrix), so a verifier need not know about difference bases and only performs standard $v^\\top G v$ expansion and PSD tests.")
p("在离线数值搜索阶段（处理约化参数 $Q$ 的上三角非对角元与对角元系数）时，展开 $TQT^{\\top}$ 后每个非对角参数 $Q_{ij}\\,(i<j)$ 对应的基多项式为 $2\\,\\tilde m_i\\tilde m_j\\cdot(\\text{乘子})$，对角参数 $Q_{ii}$ 对应 $\\tilde m_i^2\\cdot(\\text{乘子})$；这一系数规则与 SymPy/精确多项式字典乘法逐项一致。本文选用的完整模板如表 2 所示。",
  "During offline numerical search over reduced parameters (the upper-triangular entries of $Q$), each off-diagonal parameter $Q_{ij}$ ($i<j$) maps to basis polynomial $2\\,\\tilde m_i\\tilde m_j\\cdot(\\text{multiplier})$ and each diagonal $Q_{ii}$ to $\\tilde m_i^2\\cdot(\\text{multiplier})$, matching exact polynomial dictionary multiplication. The full template used in this work is given in Table 2.")
table("表 2　Positivstellensatz 模板分块结构（参数变量维度 378）",
      "Table 2. Block structure of the Positivstellensatz template (parameter dimension 378)",
      [("块", "Block"), ("乘子", "Multiplier"), ("普通基与项数", "Ordinary basis (count)"), ("约化维数", "Reduced dim."), ("约化/导出尺寸", "Reduced / exported size")],
      [
          [("$S_0$（纯 SOS）", "$S_0$ (pure SOS)"), "$1$", ("$\\mathcal{M}_{\\le3}$（20 项）", "$\\mathcal{M}_{\\le3}$ (20)"), "19", "$19\\times19$ / $20\\times20$"],
          ["$uS_u$", ("$u$（约束 1）", "$u$ (constr. 1)"), ("$\\mathcal{M}_{\\le2}$（10 项）", "$\\mathcal{M}_{\\le2}$ (10)"), "9", "$9\\times9$ / $10\\times10$"],
          ["$vS_v$", ("$v$（约束 2）", "$v$ (constr. 2)"), ("$\\mathcal{M}_{\\le2}$（10 项）", "$\\mathcal{M}_{\\le2}$ (10)"), "9", "$9\\times9$ / $10\\times10$"],
          ["$wS_w$", ("$w$（约束 3）", "$w$ (constr. 3)"), ("$\\mathcal{M}_{\\le2}$（10 项）", "$\\mathcal{M}_{\\le2}$ (10)"), "9", "$9\\times9$ / $10\\times10$"],
          ["$uvS_{uv}$", ("$uv$（约束 1·2）", "$uv$ (constr. 1·2)"), ("$\\mathcal{M}_{\\le1}$（4 项）", "$\\mathcal{M}_{\\le1}$ (4)"), "3", "$3\\times3$ / $4\\times4$"],
          ["$vwS_{vw}$", ("$vw$（约束 2·3）", "$vw$ (constr. 2·3)"), ("$\\mathcal{M}_{\\le1}$（4 项）", "$\\mathcal{M}_{\\le1}$ (4)"), "3", "$3\\times3$ / $4\\times4$"],
          ["$wuS_{wu}$", ("$wu$（约束 3·1）", "$wu$ (constr. 3·1)"), ("$\\mathcal{M}_{\\le1}$（4 项）", "$\\mathcal{M}_{\\le1}$ (4)"), "3", "$3\\times3$ / $4\\times4$"],
          [("$H\\cdot g_0$（等式乘子）", "$H\\cdot g_0$ (equality)"), "$u^2+v^2+w^2-3$", ("$\\mathcal{M}_{\\le4}$（35 项）", "$\\mathcal{M}_{\\le4}$ (35)"), "—", ("35 个自由系数", "35 free coeffs")],
      ])
p("这里 $\\mathcal{M}_{\\le d}=\\{u^iv^jw^k:\\ i,j,k\\in\\mathbb{Z}_{\\ge0},\\ i+j+k\\le d\\}$（按 $(i+j+k, i, j, k)$ 字典序排列，首项为 $m_0=1$）。7 个 SOS 块的约化上三角参数数之和为 $\\binom{20}{2}+3\\binom{10}{2}+3\\binom{4}{2}=190+135+18=343$，加上 $H$ 的 35 个自由系数，总参数数为 $343+35=378$。将目标恒等式两边按所有出现的单项式指数合并同类项（最高次数 6，共 84 个不同单项式指数），得到整数线性系统\n$$A y=b,\\qquad A\\in\\mathbb{Z}^{84\\times378},\\quad b\\in\\mathbb{Z}^{84}.$$",
  "Here $\\mathcal{M}_{\\le d}=\\{u^iv^jw^k:\\ i,j,k\\in\\mathbb{Z}_{\\ge0},\\ i+j+k\\le d\\}$ ordered lexicographically by $(i+j+k, i, j, k)$ with constant $m_0=1$ first. The number of reduced upper-triangular parameters of the seven SOS blocks is $\\binom{20}{2}+3\\binom{10}{2}+3\\binom{4}{2}=190+135+18=343$; together with the 35 free coefficients of $H$, the parameter vector has dimension $343+35=378$. Equating coefficients of all 84 distinct monomials occurring in the identity yields an integer linear system\n$$A y=b,\\qquad A\\in\\mathbb{Z}^{84\\times378},\\quad b\\in\\mathbb{Z}^{84}.$$")
p("用浮点 SVD 精确测定 $A$ 的秩为 81，零空间维数为 $378-81=297$（超定方程 $84-81=3$ 行的系数与右端项严格相容，最小二乘初始线性残差为 $2.96\\times10^{-14}$，证实该模板在纯线性代数层面是相容的，问题仅在于半正定锥约束）。",
  "Floating-point SVD confirms that $A$ has rank 81 and nullity $378-81=297$; the $84-81=3$ redundant equations are strictly consistent with the right-hand side (initial least-squares residual $2.96\\times10^{-14}$). Thus the template is consistent at the purely linear-algebraic level, and the entire difficulty lies in the positive-semidefinite cone constraints.")

# ---------------- Section 4 ----------------
h1("4. 数值搜索与精确有理重构", "4. Numerical Search and Exact Rational Reconstruction", "sec4")
h2("4.1 数值求解策略的对比", "4.1 Comparison of Numerical Search Strategies")
p("我们如实记录了三条数值路线的表现，以避免把偶然成功的数值方法描述为通用可靠算法：",
  "We report the behavior of three numerical approaches transparently, so that an incidental success is not mistaken for a universally reliable algorithm:")
p("(1) 交替投影（Alternating Projections）：在「满足线性等式 $Ay=b$ 的仿射子空间」与「各块半正定锥的直积」之间交替投影。在维度高达 297 的大零空间与 $(1,1,1)$ 点 Gram 核奇异（差基在取等点塌缩）的共同作用下，迭代点在零空间内漂移发散，最小特征值一度跌至 $-265$。",
  "(1) Alternating projections between the affine subspace $\\{y:Ay=b\\}$ and the Cartesian product of PSD cones. Coupled with a large 297-dimensional nullspace and singular Gram kernels induced by the collapsing difference basis at $(1,1,1)$, iterates drift inside the nullspace and diverge, with minimum eigenvalues dropping to as low as $-265$.")
p("(2) 固定步长 ADMM（交替方向乘子法）：在无约束大零空间上采用固定 $\\rho$ 的 ADMM 时，原始残差呈约 $1.071$ 倍的几何级数放大，表现为典型的两凸集交集数值不稳定。同时其线性投影若误用矩阵左奇异向量 $U$（列空间基）而非参数空间的零空间基 $N\\in\\mathbb{R}^{378\\times297}$，还会直接导致维度与投影定义错误。",
  "(2) Fixed-step ADMM: using a fixed penalty $\\rho$ in the presence of a large unconstrained nullspace caused primal residuals to grow geometrically by a factor of about $1.071$, characteristic of numerical infeasibility/stagnation between convex sets. We also note that projecting onto $\\ker A$ requires the nullspace basis $N\\in\\mathbb{R}^{378\\times297}$ of the parameter space rather than the left singular vectors $U$ (which span column space).")
p("(3) 零空间参数化 + Adam 特征值惩罚（最终采用）：令 $y=y_{\\mathrm{part}}+Nz$（$z\\in\\mathbb{R}^{297}$），则对任意 $z$ 恒有 $Ay=b$ 精确成立，把约束优化彻底化为无约束流形上的非光滑优化。定义损失函数为各块矩阵中低于目标裕度 $\\mu$ 的特征值平方惩罚：\n$$L(z)=\\sum_{b=1}^{7}\\ \\sum_{\\lambda_j(G_b)<\\mu}\\bigl(\\lambda_j(G_b)-\\mu\\bigr)^2,$$\n其关于 $z$ 的梯度由对称矩阵特征向量解析微分链式传回 $N^{\\top}$ 计算（非对角参数梯度乘 2 以对应 $G_{ij}$ 与 $G_{ji}$ 同步变化）。采用 $\\mu$ 随迭代从 $0$ 渐升到目标值、步长带 warmup 的 Adam 优化器，最终得到所有 7 块严格正定的内点解（最小特征值约 $5.0075\\times10^{-3}$）。",
  "(3) Nullspace parameterization + Adam eigenvalue penalty (adopted): writing $y=y_{\\mathrm{part}}+Nz$ with $z\\in\\mathbb{R}^{297}$, $Ay=b$ holds for every $z$, reducing constrained search to unconstrained nonsmooth optimization. We minimize the squared hinge penalty of eigenvalues below a target margin $\\mu$:\n$$L(z)=\\sum_{b=1}^{7}\\ \\sum_{\\lambda_j(G_b)<\\mu}\\bigl(\\lambda_j(G_b)-\\mu\\bigr)^2,$$\ncomputing the gradient analytically via symmetric eigendecomposition backpropagation and multiplying by $N^{\\top}$ (off-diagonal entries scaled by 2 to account for symmetric sharing). Using Adam with margin annealing of $\\mu$ and learning-rate warmup, we obtained a strictly interior point for all seven blocks (minimum eigenvalue approximately $5.0075\\times10^{-3}$).")

h2("4.2 LLL 整数零空间基与统一十进制分母有理化", "4.2 LLL Integer Nullspace Basis and Uniform Terminating-Decimal Rationalization")
p("从浮点可行解 $y_{\\mathrm{num}}$ 到精确有理证书，最常见也最危险的陷阱是直接对 $A_{\\mathrm{piv}}^{-1}$ 回代四舍五入后的自由变量：矩阵 $A_{\\mathrm{piv}}$ 的逆含有几十位分母，回代后所有系数分母迅速膨胀至 $10^{70}$ 量级，Gram 元素经分解与平方展开后分子高达 151 位。在实测中，这种大分母证书虽然能两次通过 Lean 内核（约 403 秒），但 Lean 的 ring 策略在数千项有理式通分时会将成千上万个分母做最小公倍数相乘，一旦机器 CPU 负载较高就可能耗时超过 30 分钟仍不收敛。",
  "Going from a floating-point feasible point $y_{\\mathrm{num}}$ to an exact rational certificate, a common trap is to round free variables and back-substitute through $A_{\\mathrm{piv}}^{-1}$. The inverse of the pivot submatrix $A_{\\mathrm{piv}}$ contains denominators with dozens of digits; back-substitution inflates every coefficient denominator to the scale of $10^{70}$, and expanded Gram entries acquire numerators of 151 decimal digits. In our tests, such large-denominator certificates did pass the Lean kernel twice (in about 403 s), but Lean's ring tactic forms least common multiples across thousands of rational denominators during normalization, taking over 30 minutes without finishing under heavier CPU load.")
p("为彻底解决这一性能瓶颈，本文设计了小系数整数化参数化（算法 1）：",
  "To eliminate this bottleneck entirely, we designed a small-integer parameterization (Algorithm 1):")
B.append({"t": "algo",
    "zh": "算法 1　短十进制系数精确有理证书构造\n输入：整数矩阵 $A\\in\\mathbb{Z}^{84\\times378}$、右端向量 $b\\in\\mathbb{Z}^{84}$、收敛的浮点内点 $y_{\\mathrm{num}}$。\n步骤 1（小整数特解）：用贪心浮点独立列筛选选出 81 个主元列与 81 个独立行，做精确有理 Gauss–Jordan 消元得到特解 $y_{\\mathrm{part}}=y_{\\mathrm{int}}/D_0$（$D_0$ 为分母最小公倍数）。实测本题 $D_0=2$。\n步骤 2（整数零空间基 + LLL）：用 SymPy 精确 nullspace() 求有理零空间基，每个基向量乘以分母最小公倍数并除以最大公因数化为原始整数向量，组成矩阵 $B\\in\\mathbb{Z}^{378\\times297}$；对 $B^{\\top}$ 做 LLL 格基约化得到 $B_{\\mathrm{LLL}}$，其所有元素满足 $|B_{\\mathrm{LLL}}(i,j)|\\le2$，且精确满足 $A\\cdot B_{\\mathrm{LLL}}=0$。\n步骤 3（统一分母整数回代）：令缩放因子 $S=10^k$（从 $k=4$ 起尝试）、统一分母 $D=D_0\\cdot S$。取自由坐标 $z_{\\mathrm{num}}$ 使 $y_{\\mathrm{num}}\\approx y_{\\mathrm{part}}+B_{\\mathrm{LLL}}z_{\\mathrm{num}}$（最小二乘拟合），令 $m=\\mathrm{round}(S\\,z_{\\mathrm{num}})\\in\\mathbb{Z}^{297}$。构造整数分子向量\n$$Y_{\\mathrm{int}}=S\\cdot y_{\\mathrm{int}}+D_0\\cdot B_{\\mathrm{LLL}}\\,m\\ \\in\\ \\mathbb{Z}^{378},\\qquad y_{\\mathrm{rat}}=\\frac{1}{D}Y_{\\mathrm{int}}.$$\n步骤 4（精确验证）：检验 $A y_{\\mathrm{rat}}=b$ 的精确有理残差为零，并对所有块的导出 Gram 矩阵 $G_b$ 做精确有理 Schur 补检验；若某块非严格 PSD，则将 $k$ 加 1（放大 $S$ 与 $D$ 以减小取整扰动）后重试。",
    "en": "Algorithm 1. Construction of short-decimal exact rational certificates\nInput: integer matrix $A\\in\\mathbb{Z}^{84\\times378}$, integer vector $b\\in\\mathbb{Z}^{84}$, converged floating-point interior point $y_{\\mathrm{num}}$.\nStep 1 (small-integer particular solution): greedily select 81 linearly independent pivot columns and 81 independent rows; run exact rational Gauss–Jordan elimination to obtain $y_{\\mathrm{part}}=y_{\\mathrm{int}}/D_0$ ($D_0$ = least common multiple of denominators). Here $D_0=2$.\nStep 2 (integer nullspace basis + LLL): compute the exact rational nullspace basis with SymPy nullspace(), scale each basis vector by the LCM of denominators and divide by its GCD to get primitive integer vectors, forming $B\\in\\mathbb{Z}^{378\\times297}$. Apply LLL reduction to the rows of $B^{\\top}$ to obtain $B_{\\mathrm{LLL}}$ whose entries satisfy $|B_{\\mathrm{LLL}}(i,j)|\\le2$ and exactly $A\\cdot B_{\\mathrm{LLL}}=0$.\nStep 3 (integer back-substitution over a common denominator): set $S=10^k$ (starting at $k=4$) and $D=D_0\\cdot S$. Fit $z_{\\mathrm{num}}$ to $y_{\\mathrm{num}}\\approx y_{\\mathrm{part}}+B_{\\mathrm{LLL}}z_{\\mathrm{num}}$ by least squares, and let $m=\\mathrm{round}(S\\,z_{\\mathrm{num}})\\in\\mathbb{Z}^{297}$. Form the integer numerator vector\n$$Y_{\\mathrm{int}}=S\\cdot y_{\\mathrm{int}}+D_0\\cdot B_{\\mathrm{LLL}}\\,m\\ \\in\\ \\mathbb{Z}^{378},\\qquad y_{\\mathrm{rat}}=\\frac{1}{D}Y_{\\mathrm{int}}.$$\nStep 4 (exact verification): verify that $A y_{\\mathrm{rat}}=b$ holds with zero rational residual and check exact rational Schur-complement PSD of every exported Gram matrix $G_b$. If any block fails PSD, increment $k$ (enlarging $S$ and $D$ to reduce rounding perturbation) and retry."})
thm("命题", "Proposition", "4.1", "统一分母构造的线性精确性", "Exact Linear Feasibility of the Uniform-Denominator Construction",
    "由算法 1 步骤 3 构造的 $y_{\\mathrm{rat}}$ 严格满足 $A y_{\\mathrm{rat}}=b$（精确有理等式，残差为零），且所有分量分母均整除 $D=D_0\\cdot S$。",
    "The vector $y_{\\mathrm{rat}}$ produced in Step 3 of Algorithm 1 satisfies $A y_{\\mathrm{rat}}=b$ as an exact rational identity (zero residual), and every component denominator divides $D=D_0\\cdot S$.")
p("证明：由 $A y_{\\mathrm{int}}=D_0 b$、$A B_{\\mathrm{LLL}}=0$ 及整数矩阵与整数向量的闭合性，\n$$A Y_{\\mathrm{int}}=A(S\\,y_{\\mathrm{int}})+A(D_0 B_{\\mathrm{LLL}} m)=S D_0 b=D\\,b,$$\n两边除以 $D$ 即得 $A y_{\\mathrm{rat}}=b$。由于 $Y_{\\mathrm{int}}$ 全部分量为整数，$y_{\\mathrm{rat}}=Y_{\\mathrm{int}}/D$ 的各分量分母在约分后均为 $D$ 的因数。这一性质同时决定了 Lean ring 通分时所需的最小公倍数上界：所有系数分母都只含因子 2 与 5（当 $D_0=2$ 时），通分不再产生数千位的大素数分母。此外实现中曾漏乘 $D_0$ 因子（导致自由方向 $z$ 被意外缩放 $1/D_0$ 而偏离可行内点），该错误被精确 PSD 检验当场捕获并修正——这再次说明精确复核不可省略。□",
  "Proof: From $A y_{\\mathrm{int}}=D_0 b$, $A B_{\\mathrm{LLL}}=0$, and closure under integer linear combinations,\n$$A Y_{\\mathrm{int}}=A(S\\,y_{\\mathrm{int}})+A(D_0 B_{\\mathrm{LLL}} m)=S D_0 b=D\\,b,$$\nand dividing by $D$ gives $A y_{\\mathrm{rat}}=b$. Since $Y_{\\mathrm{int}}$ is integer-valued, every reduced denominator of $Y_{\\mathrm{int}}/D$ divides $D$. Hence all denominators only involve prime factors 2 and 5 (for $D_0=2$), bounding least common multiples during Lean's ring normalization. During implementation, omitting the factor $D_0$ (which inadvertently halved the free direction $z$ and moved it out of the interior) was immediately caught by exact PSD verification and fixed—a concrete reminder that exact checking is indispensable. □")
p("在本题中，算法 1 在 $k=4$（$S=10^4$、$D=20000$）即一次通过全部精确验证。导出到 JSON 的 7 个普通基 Gram 矩阵（$20,10,10,10,4,4,4$ 阶）的全部系数与 $H$ 系数的约分后最大分母实际为 $10000$（均整除 $20000$），每块最大分子绝对值均不超过 $20453$。",
  "For this problem, Algorithm 1 passed all exact checks at the very first setting $k=4$ ($S=10^4$, $D=20000$). In the exported ordinary-basis Gram matrices of orders $20,10,10,10,4,4,4$ and in $H$, the largest reduced denominator is $10000$ (all dividing $20000$), and the largest absolute numerator in every block is at most $20453$.")
table("表 3　导出证书 7 个 Gram 块的精确检验摘要",
      "Table 3. Summary of exact checks on the seven exported Gram blocks",
      [("块", "Block"), ("mult 下标", "mult indices"), ("尺寸", "Size"), ("最大分子", "Max |num.|"), ("最大分母", "Max den."), "$S_b(1,1,1)$", ("最小特征值*", "Min eig.*"), ("精确检验", "Exact test")],
      [
          [("$S_0$（块 0）", "0 ($S_0$)"), "[]", "20×20", "17661", "10000", "0", "5.0513×10⁻³", "PASS"],
          [("$S_u$（块 1）", "1 ($S_u$)"), "[1]", "10×10", "8663", "10000", "0", "1.1291×10⁻²", "PASS"],
          [("$S_v$（块 2）", "2 ($S_v$)"), "[2]", "10×10", "6823", "10000", "0", "1.1213×10⁻²", "PASS"],
          [("$S_w$（块 3）", "3 ($S_w$)"), "[3]", "10×10", "20453", "10000", "0", "1.1926×10⁻²", "PASS"],
          [("$S_{uv}$（块 4）", "4 ($S_{uv}$)"), "[1,2]", "4×4", "903", "10000", "0", "1.9801×10⁻²", "PASS"],
          [("$S_{vw}$（块 5）", "5 ($S_{vw}$)"), "[2,3]", "4×4", "2197", "10000", "0", "2.0143×10⁻²", "PASS"],
          [("$S_{wu}$（块 6）", "6 ($S_{wu}$)"), "[3,1]", "4×4", "1019", "10000", "0", "2.7514×10⁻²", "PASS"],
      ])
B.append({"t": "tablenote",
    "zh": "注：表中「最小特征值」为约化矩阵 $Q_{\\mathrm{red}}$ 的浮点参考值，便于直观判断严格内点裕度；形式证明的判定依据完全来自精确有理 Schur 补测试（PASS），不依赖任何浮点特征值。$S_b(1,1,1)=0$ 为精确有理求和结果。",
    "en": "Note: the minimum eigenvalues are floating-point reference values of the reduced matrices $Q_{\\mathrm{red}}$, reported only to illustrate strict interior margins. Formal acceptance rests exclusively on exact rational Schur-complement tests (PASS), never on floating-point eigenvalues. Values $S_b(1,1,1)=0$ are exact rational sums."})

# ---------------- Section 5 ----------------
h1("5. 验证架构：DMVK 精确内核与 Lean 4 形式化导出", "5. Verification Architecture: The DMVK Exact Kernel and Lean 4 Export", "sec5")
h2("5.1 DMVK 的 Positivstellensatz 模块升级", "5.1 Upgrading DMVK with a Positivstellensatz Module")
p("升级后的 DMVK（版本号 0.2.0）新增独立模块 src/psatz.rs（800 行 Rust 代码）与两个 CLI 命令：psatz-check（精确有理复核）与 psatz-lean（精确复核通过后导出并执行 Lean 内核证明）。内核本身不承担完备的 Positivstellensatz 自动搜索（这一任务由外部脚本完成），而是把外部证书当作不可信输入进行严格验证。这符合「搜索与验证分离」的可信计算原则。",
  "Upgraded DMVK (version 0.2.0) introduces a dedicated module src/psatz.rs (800 lines of Rust) and two CLI commands: psatz-check (exact rational verification) and psatz-lean (export and run Lean kernel proof after exact verification passes). The kernel itself does not attempt complete automatic Positivstellensatz search (which is done by external scripts); instead it treats any external certificate as untrusted input and verifies it strictly. This follows the established trust principle of separating search from verification.")
table("表 4　psatz-v1 证书格式字段与安全约束",
      "Table 4. Schema fields and safety rules of the psatz-v1 certificate format",
      [("字段", "Field"), ("类型", "Type"), ("语义与强制约束", "Semantics and enforced rules")],
      [
          ["schema", ("字符串", "string"), ("固定为 \"psatz-v1\"，其他版本直接报错", "Must be \"psatz-v1\"; others rejected")],
          ["vars（可选但强烈建议）", ("字符串数组", "string[]"), ("按变量名映射到内部槽位，免疫出场顺序错位", "Maps dimensions to internal slots by variable name")],
          ["blocks[].mult", ("整数数组", "int[]"), ("非负约束下标（多元素为乘积，空数组为 1）；禁止引用等式约束", "Nonnegative constraint indices (product if >1); equality indices forbidden")],
          ["blocks[].basis", ("二维整数数组", "int[][]"), ("普通单项式指数，不重复；长度 1..=64，维度等于自由变量数", "Distinct monomial exponents; length 1..=64 matching number of free variables")],
          ["blocks[].gram", ("字符串方阵", "string[][]"), ("精确有理串（整数或 a/b），拒绝浮点小数串；须精确 Schur 补 PSD", "Exact rationals (int or a/b); decimal floats rejected; exact Schur PSD required")],
          ["eq_mults[].constraint", ("整数下标", "integer"), ("必须为 = 型等式约束的下标", "Must be the index of an equality (=) constraint")],
          ["eq_mults[].terms", ("对象数组", "object[]"), ("每项含 exp 与 coeff，描述自由系数多项式 H", "Each item has exp and coeff, forming free polynomial H")],
      ])
p("显式 vars 字段不是多余的装饰，而是实测踩坑后补上的关键防线。DMVK 内部的变量符号表（VarTable）槽位按变量在命题字符串中首次出现的顺序分配。由于多项式字符串按单项式总次数与指数排序输出，本题首项是 $-3$ 之后的 $w$ 一次项，内部槽位顺序变成了 $[w,v,u]$，而非书写者习惯的 $[u,v,w]$。在开发过程中，Python 端自称「恒等式残差为 0」的证书，交给未做变量名映射的 DMVK 复核时立刻报出 50 个非零残差项（如 $w$ 一次项系数达 $10^{100}$ 量级的分母）——独立复核引擎当场识破了坐标错位。加入 vars:[\"u\",\"v\",\"w\"] 后，验证器按变量名重排坐标，并在测试集中覆盖了逆序、未知变量名、重复变量名的拒绝用例。",
  "The explicit vars field is not cosmetic; it was added after a real caught failure. DMVK's internal variable table (VarTable) assigns slots in the order variables first appear in the proposition string. Because our polynomial string was sorted by total degree and exponent, the first linear term was in $w$, making the internal slot order $[w,v,u]$ rather than $[u,v,w]$. During development, a certificate for which the Python generator claimed zero residual failed DMVK verification with 50 nonzero residual monomials. The independent verifier immediately exposed the coordinate permutation. With vars:[\"u\",\"v\",\"w\"], the verifier permutes coordinates by variable name, and unit tests cover reversed, unknown, and duplicate variable names.")
p("此外，在 psatz 命题解析中，命题关系 $P\\ge0$ 的目标多项式取 $\\mathrm{lhs}-\\mathrm{rhs}$（$P\\le0$ 取 $\\mathrm{rhs}-\\mathrm{lhs}$）；约束中的 $>=,>$ 统一映射为非负源 $g=\\mathrm{lhs}-\\mathrm{rhs}\\ge0$（闭半代数集语义，$>$ 不被解释为严格正性证明），$<=,<$ 映射为 $\\mathrm{rhs}-\\mathrm{lhs}$，$=$ 映射为等式多项式 $E=\\mathrm{lhs}-\\mathrm{rhs}$，$\\ne$ 因属于开集约束而不属于闭半代数集 Positivstellensatz 范围，直接拒绝。恒等式核对的精确形式为\n$$P=\\sum_{b} \\Bigl(\\prod_{c\\in\\mathrm{mult}_b} g_c\\Bigr)\\Bigl(\\sum_{i,j}(G_b)_{ij}\\,\\mathbf{m}_{b,i}\\mathbf{m}_{b,j}\\Bigr)+\\sum_{k} H_k\\cdot E_k,$$\n右侧用 BTreeMap 索引单项式做精确有理加法与乘法，最终用残差多项式 residual = total.sub(&prob.target) 是否恒等于零作唯一判据。",
  "In psatz problem preparation, the target polynomial of $P\\ge0$ is $\\mathrm{lhs}-\\mathrm{rhs}$ (and $\\mathrm{rhs}-\\mathrm{lhs}$ for $P\\le0$). Constraints $>=,>$ map to nonnegativity sources $g=\\mathrm{lhs}-\\mathrm{rhs}\\ge0$ (closed-semialgebraic semantics; $>$ is not treated as a strict-positivity certificate), $<=,<$ map to $\\mathrm{rhs}-\\mathrm{lhs}$, and $=$ maps to $E=\\mathrm{lhs}-\\mathrm{rhs}$. Open-set constraints $\\ne$ are rejected. The exact identity checked is\n$$P=\\sum_{b} \\Bigl(\\prod_{c\\in\\mathrm{mult}_b} g_c\\Bigr)\\Bigl(\\sum_{i,j}(G_b)_{ij}\\,\\mathbf{m}_{b,i}\\mathbf{m}_{b,j}\\Bigr)+\\sum_{k} H_k\\cdot E_k,$$\nexpanded with exact rational arithmetic over BTreeMap-indexed monomials, and accepted only if the residual polynomial total.sub(&prob.target) is identically zero.")

h2("5.2 精确 LDLᵀ 平方分解与 Lean 内核独立证明", "5.2 Exact Rational LDLᵀ Decomposition and Independent Lean Kernel Proofs")
p("通过 psatz-check 后得到状态 CERTIFIED（精确有理证书复核通过）。但 CERTIFIED 依赖 DMVK 自身的多项式引擎正确性；为了获得更高保证等级，psatz-lean 进一步把证书翻译成 Lean 4 定理并交给 Lean 内核独立检查。",
  "Passing psatz-check yields CERTIFIED (exact rational certificate verification passed). Because CERTIFIED relies on DMVK's own polynomial engine, psatz-lean goes further: it translates the verified certificate into a Lean 4 theorem and submits it to the Lean kernel for independent checking.")
p("第一步是把每个已验证 PSD 的 Gram 矩阵 $G$ 精确分解为平方和。psatz.rs 中的 gram_to_squares 实现带行列置换的精确有理对称高斯消元（LDLᵀ）：在第 $k$ 步若当前对角线下方存在非零主元，则将其所在行、列同步交换到第 $k$ 位（同步交换已存储列的对应分量与基单项式顺序数组），计算乘子 $l_{ik}=m_{ik}/p_k$ 并更新 Schur 补 $m_{ij}\\leftarrow m_{ij}-m_{ik}m_{kj}/p_k$；若剩余对角元全为 0，由 PSD 性质剩余子矩阵必为零矩阵，算法直接终止。所得有理权重 $d_k=p_k>0$ 与多项式 $q_k=\\sum_r L_{rk}\\,m_{\\pi(r)}$，在函数内部还要再做一次精确展开自检 $\\sum d_k q_k^2 = v^{\\top} G v$，不一致即报错退出。",
  "First, every verified PSD Gram matrix $G$ is decomposed into an exact sum of squares. The function gram_to_squares in psatz.rs performs exact rational symmetric Gaussian elimination (LDLᵀ) with simultaneous row and column permutations: at step $k$, if a nonzero diagonal pivot exists below, its row and column are swapped into position $k$ (swapping corresponding entries of previously stored L-columns and the basis permutation array); multipliers $l_{ik}=m_{ik}/p_k$ and Schur updates $m_{ij}\\leftarrow m_{ij}-m_{ik}m_{kj}/p_k$ are applied. If all remaining diagonal entries vanish, positive semidefiniteness forces the remaining matrix to be identically zero and the loop terminates. The resulting positive rational weights $d_k=p_k$ and polynomials $q_k=\\sum_r L_{rk}m_{\\pi(r)}$ are internally cross-checked by exact polynomial expansion against $v^{\\top}Gv$ before returning.")
p("第二步是构造不依赖 DMVK 判定器的 Lean 证明项（proof terms）。对非零有理权重 $d_k$，生成平方非负性证明项 sq_nonneg(q_k)（调用 Mathlib 定理 sq_nonneg : ∀ a : ℝ, 0 ≤ a ^ 2），再用 mul_nonneg (by norm_num) 证明 $d_k q_k^2\\ge0$。多乘子块通过约束前提假设 $h_i:0\\le g_i$ 反复应用 mul_nonneg 构造乘积非负性证明，避免把所有非负项一次性展开丢给单一自动化策略。等式约束尾巴 $H_k E_k$ 通过 rw [h_c]（利用前提 $E_k=0$）重写为 $0$ 后用 ring 化简。",
  "Second, it constructs Lean proof terms that do not rely on DMVK's verifier. For each positive rational weight $d_k$, it emits sq_nonneg(q_k) (using Mathlib's theorem sq_nonneg : ∀ a : ℝ, 0 ≤ a ^ 2) and proves $d_k q_k^2\\ge0$ with mul_nonneg (by norm_num). Multi-constraint multiplier blocks apply mul_nonneg repeatedly to premise hypotheses $h_i:0\\le g_i$ rather than delegating to a monolithic black-box tactic. Equality tails $H_k E_k$ are rewritten to $0$ via rw [h_c] (using premise $E_k=0$) and simplified by ring.")
p("在工程实现中，Lean 证明导出还解决了两个现实问题。其一，Lean 默认最大递归深度 maxRecDepth=512 在数千个嵌套加法和平方项的单行表达式上不足，会报 maximum recursion depth has been reached 并把出错定理临时填为 sorryAx——我们的导出器不仅在文件头显式设置 set_option maxRecDepth 200000 与 set_option maxHeartbeats 4000000，而且将目标多项式与各块桥接拆成多个独立 have 小引理分别用 ring 闭合，避免单个 45 万字符的深嵌套巨型项。其二，prove_with_lean 拒绝只看退出码，而是同时检查标准输出中无编译错误、包含定理名 dmvk_psatz 且不包含字符串 sorryAx（并实际编译时核查 #print axioms 的打印结果）。",
  "In engineering practice, two further issues had to be solved for Lean export. First, Lean's default maxRecDepth of 512 overflows on single-line expressions with thousands of nested sums and squares, reporting maximum recursion depth has been reached and substituting sorryAx for failed declarations during error recovery. Our exporter sets set_option maxRecDepth 200000 and set_option maxHeartbeats 4000000 and splits the bridge identity into separate have lemmas closed by ring, avoiding a single 450,000-character nested term. Second, prove_with_lean never trusts exit codes alone: it checks the absence of compiler errors, the presence of the theorem name dmvk_psatz, and the absence of sorryAx in the #print axioms output.")
p("本轮攻关前，DMVK 的 Lean 集成在本机还存在一个隐蔽降级缺陷：默认全量 import Mathlib 在 Windows 上会映射大量 .olean 文件，触发 failed to allocate ... .olean 使 mathlib_available() 探测失败，进而静默回退到核心库（导致本可由 Mathlib 证明的命题报未启用 Mathlib）。我们将其改为默认窄导入（Mathlib.Basic.Real.Basic、Mathlib.Tactic.Ring、Mathlib.Tactic.NormNum、Mathlib.Tactic.Linarith、Mathlib.Tactic.FieldSimp；命题含 sin/cos 时追加三角模块），支持环境变量 DMVK_MATHLIB_IMPORTS 覆盖与 DMVK_MATHLIB_FULL=1 回全量；同时将每个类型候选的多次策略串行启动合并为单个 Lean 进程内运行 first 组合子策略（分支以 <;> done / <;> ring 防止 field_simp 半成功陷阱），并用全局互斥锁串行化 Lean 子进程以保护 Windows 内存提交额度。",
  "Before this work, DMVK's Lean integration suffered a silent degradation on Windows: default full import Mathlib mapped a huge number of .olean files at once, causing failed to allocate ... .olean during probing and falling back silently to core tactics. We switched to narrow default imports (Mathlib.Basic.Real.Basic, Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum, Mathlib.Tactic.Linarith, Mathlib.Tactic.FieldSimp, plus trigonometric modules when sin/cos occur), configurable via DMVK_MATHLIB_IMPORTS or DMVK_MATHLIB_FULL=1. Each tactic search now runs inside one Lean process per type candidate via a first combinator (guarded with <;> done or <;> ring against partial success of field_simp), and a global mutex serializes Lean child processes to protect Windows commit limits.")
flow([
    ("外部数值搜索与精确有理化\n（Python + NumPy + SymPy LLL）", "Offline numerical search & rationalization\n(Python + NumPy + SymPy LLL)"),
    ("DMVK psatz-check\n精确有理 Schur 补 PSD + 恒等式 → CERTIFIED", "DMVK psatz-check\nExact rational Schur PSD + identity → CERTIFIED"),
    ("DMVK 导出 Lean 源码\n精确 LDLᵀ → sq_nonneg / mul_nonneg", "DMVK exports Lean source\nExact LDLᵀ → sq_nonneg / mul_nonneg"),
    ("Lean 4.37.1 内核编译\n# print axioms 无 sorryAx → PROVEN", "Lean 4.37.1 kernel check\n#print axioms without sorryAx → PROVEN"),
])

# ---------------- Section 6 ----------------
h1("6. 验证结果与独立复现", "6. Verification Results and Independent Reproduction", "sec6")
p("我们的最终交付不止于通分后的多项式命题，而是把原题分式不等式本身也做成了 Lean 内核直接证明的定理。在 Q2524918Poly.lean 编译得到预编译目标文件 Q2524918Poly.olean 后，Q2524918Original.lean 通过 import Q2524918Poly 引入 dmvk_psatz，并陈述定理 q2524918_original：对任意实数 x,y,z 满足 hx : 0 ≤ x、hy : 0 ≤ y、hz : 0 ≤ z 及 hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 12，直接证明 (x + y) / (4 + y * z) + (y + z) / (4 + x * z) + (x + z) / (4 + x * y) ≥ (3 : ℝ) / 2。",
  "Our deliverable goes beyond the cleared-denominator polynomial statement: the original fractional inequality itself is proved directly by the Lean kernel. After compiling Q2524918Poly.lean into Q2524918Poly.olean, Q2524918Original.lean imports Q2524918Poly and states theorem q2524918_original: for arbitrary reals x, y, z satisfying hx : 0 ≤ x, hy : 0 ≤ y, hz : 0 ≤ z, and hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 12, it directly proves (x + y) / (4 + y * z) + (y + z) / (4 + x * z) + (x + z) / (4 + x * y) ≥ (3 : ℝ) / 2.")
p("该桥接定理的证明结构完全透明：先由 mul_nonneg 与 nlinarith 建立三个分母的正性 $d_1,d_2,d_3$（$0<4+yz$、$0<4+xz$、$0<4+xy$），再令 $u=x/2,v=y/2,w=z/2$ 代入 dmvk_psatz（注意 Lean 参数按名字 w, v, u 显式指定，规避位置顺序），然后用 field_simp [ne_of_gt d1, ne_of_gt d2, ne_of_gt d3] 与 ring 证明恒等式\n$$\\frac{x+y}{4+yz}+\\frac{y+z}{4+xz}+\\frac{x+z}{4+xy}=\\frac32+\\frac{32\\,P(x/2,y/2,z/2)}{(4+yz)(4+xz)(4+xy)},$$\n最后用 div_nonneg 证明右端分式项非负，由 linarith 完成闭合。整个桥接没有手工通分猜测系数 $32$ 的模糊空间——等式右边的常数 $32$ 同样由内核的 ring 归一化验证其精确性。",
  "The bridge proof is fully transparent: it first establishes positivity of all three denominators ($d_1,d_2,d_3$ for $0<4+yz$, $0<4+xz$, $0<4+xy$) via mul_nonneg and nlinarith, then instantiates dmvk_psatz at $u=x/2,v=y/2,w=z/2$ (passing w, v, u explicitly by name to avoid positional order mistakes). It proves the identity\n$$\\frac{x+y}{4+yz}+\\frac{y+z}{4+xz}+\\frac{x+z}{4+xy}=\\frac32+\\frac{32\\,P(x/2,y/2,z/2)}{(4+yz)(4+xz)(4+xy)}$$\nusing field_simp [ne_of_gt d1, ne_of_gt d2, ne_of_gt d3] followed by ring, proves the remaining fraction nonnegative by div_nonneg, and finishes with linarith. Even the constant $32$ in the identity is certified by the kernel's ring normalization rather than taken on trust.")
table("表 5　五条独立或半独立验证通道的结果汇总",
      "Table 5. Summary of results across five independent or semi-independent verification channels",
      [("通道", "Channel"), ("对象", "Target"), ("结论", "Verdict"), ("关键输出与耗时", "Key output and runtime")],
      [
          [("1. DMVK psatz-check", "1. DMVK psatz-check"), ("通分多项式 + 7 块", "Polynomial + 7 blocks"), "CERTIFIED", ("7 块精确 Schur 补 PSD 通过，恒等式零误差", "Exact rational PSD for all 7 blocks, zero residual")],
          [("2. DMVK psatz-lean", "2. DMVK psatz-lean"), "dmvk_psatz", "PROVEN", ("约 403 s，公理仅三公理无 sorryAx", "About 403 s, only 3 standard axioms, no sorryAx")],
          [("3. Lean 编译模块 olean", "3. Lean module .olean"), "Q2524918Poly.olean", ("退出码 0", "Exit code 0"), ("约 6 min 18 s（纯 CPU）", "About 6 min 18 s (CPU only)")],
          [("4. Lean 原分式定理", "4. Original theorem"), "q2524918_original", ("退出码 0", "Exit code 0"), ("公理 [propext, Classical.choice, Quot.sound]", "Axioms [propext, Classical.choice, Quot.sound]")],
          [("5. 纯标准库脚本", "5. Stdlib Python script"), ("JSON 独立重算", "Independent JSON check"), "VERIFIED", ("仅用 json 与 Fraction，结果完全一致", "Uses only json and Fraction; exact match")],
      ])
p("Lean 的公理列表 [propext, Classical.choice, Quot.sound] 是 Mathlib 标准数学库的常规三公理（命题外延公理、经典选择公理、商类型声音性公理），不包含 sorryAx（Lean 的「占位假证明」公理）。这证明原分式不等式在 Lean 内核逻辑体系内无懈可击。",
  "The axiom list [propext, Classical.choice, Quot.sound] consists of Lean/Mathlib's three standard classical axioms (propositional extensionality, choice, and quotient soundness) and contains no sorryAx (Lean's placeholder axiom for unproved goals). Thus the original fractional inequality is formally sound under Lean's logic.")
p("所有产物均已在 GitHub 固定 commit 永久链接下公开，任何人不安装 DMVK 也可在 30 秒内完成复核：",
  "All artifacts are public under a pinned GitHub commit permalink, allowing anyone to complete verification in under 30 seconds without installing DMVK:")
code("""# 下载证书与纯 Python 标准库验证脚本（无需任何第三方库）：
curl -L -o q2524918_psatz_clean.json https://raw.githubusercontent.com/xuanxixue/dmvk/9d9b10cf7939d2124a0f53fb9bd2b318c1dec736/research/ineq_001/certificates/q2524918_psatz_clean.json
curl -L -o standalone_verify.py https://raw.githubusercontent.com/xuanxixue/dmvk/9d9b10cf7939d2124a0f53fb9bd2b318c1dec736/research/ineq_001/scripts/standalone_verify.py
python standalone_verify.py q2524918_psatz_clean.json
# 预期输出：VERIFIED: exact rational Positivstellensatz identity and all 7 Gram blocks PSD.""")

# ---------------- Section 7 ----------------
h1("7. 局限性、学术规范与工具边界", "7. Limitations, Academic Conduct, and Tool Boundaries", "sec7")
p("(1) 模板与搜索的非完备性。本方法不是通用不等式证明器：差基模板的次数（$S_0$ 基至 3 次、$S_u$ 至 2 次、pair 块至 1 次、$H$ 至 4 次）由研究者根据自由度与矩阵规模人工选定。对更紧或更高维的不等式，增大模板维度会导致参数数按 $O(n^{2d})$ 膨胀，LLL 与精确有理 Schur 补验证的时间成本也随之上升。",
  "(1) Template and search incompleteness. This method is not a complete automatic inequality prover: template degrees (up to degree 3 for $S_0$, 2 for $S_u$, 1 for pair blocks, 4 for $H$) were chosen by the researchers based on dimension and matrix size. For tighter or higher-dimensional inequalities, enlarging templates causes $O(n^{2d})$ parameter growth and raises the cost of LLL reduction and exact Schur-complement verification.")
p("(2) 内核编译时间与证明项体积。由于 Lean 导出的证明在源码中保留了未手动预展开的乘积表达式，ring 在规范化平方和桥接等式时需展开约 $10^4$ 量级的交叉项并合并同类项，导致 Q2524918Poly.lean 单次完整编译耗时约 6 分钟，生成的 .olean 文件约 32.5 MB。后续可通过将每个线性形式 $q_k$ 用局部 let 变量抽象绑定、或输出先验中间多项式引理，将单次重编译开销降低一个数量级以上。",
  "(2) Kernel compilation time and proof-term size. Because the exported Lean proof keeps square-sum expressions in expanded form, ring normalizes roughly $10^4$ cross terms in the bridge identity. A single full compilation of Q2524918Poly.lean therefore takes about 6 minutes and produces a 32.5 MB .olean file. Abstracting each linear form $q_k$ via local let bindings or pre-proved polynomial lemmas could reduce recompilation cost by more than an order of magnitude.")
p("(3) 验证功能的覆盖边界。新增的 psatz-check 与 psatz-lean 目前仅通过 CLI 提供（尚未挂载到 DMVK 的 HTTP 与 MCP 接口），也未回写到 kernel.rs 的自动判定主流程或 Proof Trace 数学重放引擎；目标关系仅接受 >= 与 <=，不支持开集约束 != 与不等式严格性证明（即使导出 >，内核语义上仍按闭集非负处理）。",
  "(3) Coverage boundaries of the new verifier. The new psatz-check and psatz-lean commands are currently exposed via CLI only (not yet wired into DMVK's HTTP or MCP servers), and do not feed back into kernel.rs's default verdict pipeline or the Proof Trace replay engine. Target relations accept only >= and <=; open-set constraints != and strict positivity claims are unsupported (inputs with > are treated under closed-set nonnegativity semantics).")
p("(4) AI 参与与可复现性声明。本文的问题筛选、证书搜索代码编写、DMVK 模块升级与文稿组织均由 AI 助手（在用户的数学严谨性要求与纯 CPU 硬件约束下）协作完成；但没有任何数学结论依赖 AI 的语言输出。所有正面断言均由精确有理算术与 Lean 4 内核独立给出判定。",
  "(4) Statement on AI assistance and reproducibility. Problem screening, certificate-search code, DMVK module upgrades, and drafting of this paper were carried out collaboratively with an AI assistant (under the user's requirements of mathematical rigor and CPU-only hardware). However, no mathematical claim relies on language-model output: every positive assertion is certified by exact rational arithmetic and the Lean 4 kernel.")
p("(5) 署名、许可与发表规范。原题陈述归 MSE 原提问者所有；候选题筛选数据集 InequalityBench-Unified 以 CC-BY-NC-4.0 许可发布，非商业性研究与引用须保留其署名。若后续在 MSE 原帖公开回帖，我们已备好附完整可独立运行代码的英文回帖草稿，并将在回帖中同时给出 Python 标准库脚本与 Lean 源码的固定链接。",
  "(5) Attribution, licensing, and publication norms. The original problem statement belongs to its MSE poster. The InequalityBench-Unified dataset is released under CC-BY-NC-4.0; non-commercial research and citation require retaining its attribution. If we subsequently post an answer on MSE, we have prepared an English draft containing both a self-contained standard-library Python verifier and pinned links to the Lean sources.")

# ---------------- Section 8 ----------------
h1("8. 结论", "8. Conclusion", "sec8")
p("本文证明了一道自 2017 年起在 MSE 上无正式回答的循环不等式，给出了分母整除 20000 的精确有理 Positivstellensatz 证书，并由 Lean 4.37.1 内核对原题分式形式完成了无 sorry 的形式化验证。更重要的是，这一过程验证了「遇到工具短板就专项迭代工具」的路线：通过给 DMVK 增加多乘子块精确有理 Positivstellensatz 复核、精确 LDLᵀ 平方分解与 Lean 源码导出能力，我们将一个原本只能在 Python 浮点脚本里「自称成立」的计算结果，提升为可在任何通用计算机上用几十行标准库脚本或 Lean 证明助手独立复现的数学定理。工具链升级与形式证明在此相互成就：外部证书迫使验证器长出更严的肌肉，而严格的验证器又反过来当场抓住搜索端最隐蔽的坐标错位与缩放错误。",
  "We have proved a cyclic inequality with no formal answer on Math Stack Exchange since 2017, producing an exact rational Positivstellensatz certificate with denominators dividing 20000 and a sorry-free Lean 4.37.1 kernel proof of the original fractional statement. Equally important, this work validated a philosophy of upgrading verification tools whenever they fall short: by adding multi-block exact rational Positivstellensatz verification, exact LDLᵀ decomposition, and Lean export to DMVK, we turned a result that a Python floating-point script merely claimed to hold into a mathematical theorem independently reproducible with a few dozen lines of standard-library Python or a proof assistant. Toolchain upgrades and formal proof reinforced each other: external certificates forced the verifier to grow stricter, and that strict verifier in turn caught subtle coordinate and scaling mistakes on the search side.")

# ---------------- References ----------------
h1("参考文献", "References", "refs")
refs([
    "Artin, E. (1927). Über die Zerlegung definiter Funktionen in Quadrate. Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg, 5, 100–115.",
    "Schmüdgen, K. (1991). The K-moment problem for compact semi-algebraic sets. Mathematische Annalen, 289, 203–206.",
    "Putinar, M. (1993). Positive polynomials on compact semi-algebraic sets. Indiana University Mathematics Journal, 42(3), 969–984.",
    "Lasserre, J. B. (2001). Global optimization with polynomials and the problem of moments. SIAM Journal on Optimization, 11(3), 796–817.",
    "Parrilo, P. A. (2003). Semidefinite programming relaxations for semialgebraic problems. Mathematical Programming, 96(2), 293–320.",
    "Lenstra, A. K., Lenstra, H. W., & Lovász, L. (1982). Factoring polynomials with rational coefficients. Mathematische Annalen, 261, 515–534.",
    "de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. In Automated Deduction – CADE-28 (LNCS 12699, pp. 625–635). Springer.",
    "The mathlib Community (2020). The Lean mathematical library. In Proceedings of CPP 2020 (pp. 367–381). ACM.",
    f"MSE Question Q2524918 (2017). Prove this inequality $\\sum_{{\\mathrm{{cyc}}}}\\frac{{x+y}}{{4+yz}}\\ge \\frac{{3}}{{2}}$. https://math.stackexchange.com/questions/2524918/  (retrieved via official Stack Exchange API v2.3 on 2026-12-25).",
    f"Crazy / InequalityBench-Unified dataset (CC-BY-NC-4.0), entry INEQ-007746. https://huggingface.co/datasets/Crazy/InequalityBench-Unified  (accessed 2026-12-24).",
    f"DMVK repository, commit {GH_COMMIT} (psatz module, exact rational certificates, Lean 4 source files, and standalone Python verifier). {GH_BASE}",
])

# ---------------- Appendix A ----------------
h1("附录 A　证书基单项式与复核细节", "Appendix A. Certificate Monomial Bases and Verification Details", "appa")
p("为便于完全脱离 JSON 文件理解证书结构，这里给出各块在 JSON 中的 basis 数组的精确定义。令 $\\mathcal{M}_{\\le d}$ 表示所有满足 $i+j+k\\le d$ 的三元非负指数组 $(i,j,k)$，按 $(i+j+k, i, j, k)$ 升序字典序排列（保证 $(0,0,0)$ 排在第一）。则 JSON 证书中第 $b$ 块的 basis 依次为：$b=0$ 时取 $\\mathcal{M}_{\\le3}$（20 个指数数组），$b=1,2,3$ 时各取 $\\mathcal{M}_{\\le2}$（10 个指数数组），$b=4,5,6$ 时各取 $\\mathcal{M}_{\\le1}$（4 个指数数组：$(0,0,0),(0,0,1),(0,1,0),(1,0,0)$）。顶层 vars 字段为 [\"u\",\"v\",\"w\"]，即 basis 和 exp 的第 1、2、3 个分量依次对应 $u,v,w$ 的指数，与命题字符串内部的变量表顺序无关。",
  "To make the certificate basis definitions self-contained without opening the JSON file, let $\\mathcal{M}_{\\le d}$ denote all triples $(i,j,k)$ of nonnegative integers with $i+j+k\\le d$, sorted ascending lexicographically by $(i+j+k, i, j, k)$ (so $(0,0,0)$ comes first). In the JSON certificate, the basis of block $b$ is $\\mathcal{M}_{\\le3}$ (20 arrays) for $b=0$; $\\mathcal{M}_{\\le2}$ (10 arrays) for $b=1,2,3$; and $\\mathcal{M}_{\\le1}$ (4 arrays, namely $(0,0,0),(0,0,1),(0,1,0),(1,0,0)$) for $b=4,5,6$. The top-level vars field is [\"u\",\"v\",\"w\"], meaning the first, second, and third components of basis and exp are exponents of $u,v,w$ respectively, independent of the proposition string's internal variable order.")
p("约束索引对应关系：原命题字符串为「多项式 P >= 0 where u^2+v^2+w^2 = 3, u >= 0, v >= 0, w >= 0」，故 where 中 0 号约束为等式 $E_0=u^2+v^2+w^2-3=0$（对应 eq_mults[0].constraint = 0），1、2、3 号非负约束依次为 $g_1=u$、$g_2=v$、$g_3=w$。例如 mult = [3,1] 表示乘以约束 3 与约束 1 的乘积 $g_3 g_1 = wu$（与表中 $S_{wu}$ 对应，变量顺序不同但乘法交换律保证一致）。",
  "Constraint index mapping: the proposition string is \"P >= 0 where u^2+v^2+w^2 = 3, u >= 0, v >= 0, w >= 0\", so constraint 0 is the equality $E_0=u^2+v^2+w^2-3=0$ (used as eq_mults[0].constraint = 0), while nonnegative constraints 1, 2, 3 are $g_1=u$, $g_2=v$, $g_3=w$. For example, mult = [3,1] multiplies by the product $g_3 g_1 = wu$ (corresponding to $S_{wu}$; commutativity of multiplication makes the order of indices immaterial).")
p("对于纯 Python 标准库复核脚本，需要注意的一个实现细节是：在对矩阵执行主元交换时，必须同时交换行与对应的列（保持矩阵对称性），且在第 k 步遇到对角元全为 0 的余矩阵时，不能简单判定失败，而应验证余矩阵的所有元素确实精确为 0（这是半正定矩阵在秩亏缺时的正常结构——零对角元所在行在 PSD 矩阵中必全为零）。回帖与论文附带的 standalone_verify.py 已正确处理这一分支并实测通过。",
  "One subtle implementation detail in a pure-Python standard-library verifier is that when pivoting, both the row and the corresponding column must be swapped to preserve symmetry. Moreover, when all remaining diagonal entries vanish at step k, one must not fail immediately: instead verify that every remaining entry is exactly zero (since in a PSD matrix a zero diagonal entry forces its entire row and column to vanish). The standalone_verify.py script supplied with this paper handles this branch correctly and has been executed successfully.")

# Build HTML for a given lang ("zh" or "en")
CSS = """
@page { size: A4; margin: 20mm 18mm 20mm 18mm; }
* { box-sizing: border-box; }
body { font-family: "Times New Roman", "SimSun", "Songti SC", serif; font-size: 10.5pt; line-height: 1.55; color: #111; margin: 0; text-align: justify; overflow-x: hidden; }
body.zh { font-family: "SimSun", "Songti SC", "Times New Roman", serif; }
.title { font-size: 15.5pt; font-weight: bold; text-align: center; line-height: 1.35; margin: 4px 0 10px 0; font-family: "SimHei", "Microsoft YaHei", "Times New Roman", sans-serif; }
.author { text-align: center; font-size: 10.2pt; margin-bottom: 14px; color: #333; line-height: 1.5; }
.author .aname { font-size: 12.8pt; font-weight: bold; color: #111; margin-bottom: 2px; }
.author .aline { font-size: 9.8pt; color: #333; }
.abstract { background: #f7f7f7; border-left: 3px solid #444; padding: 8px 12px; margin: 0 0 8px 0; font-size: 10pt; }
.abstract .lbl { font-weight: bold; }
.kw { font-size: 9.8pt; margin: 4px 0 16px 0; padding-bottom: 10px; border-bottom: 1px solid #999; }
h1 { font-size: 13pt; font-weight: bold; margin: 16px 0 8px 0; color: #111; font-family: "SimHei", "Microsoft YaHei", "Times New Roman", sans-serif; break-after: avoid; }
h2 { font-size: 11.4pt; font-weight: bold; margin: 12px 0 6px 0; color: #111; break-after: avoid; }
p { margin: 5px 0; text-indent: 2em; }
body:not(.zh) p { text-indent: 0; }
.thm { background: #fafafa; border: 1px solid #ccc; border-left: 3px solid #2c4a70; padding: 8px 12px; margin: 10px 0; break-inside: avoid; }
.thm .head { font-weight: bold; margin-bottom: 4px; }
.proof { margin: 4px 0 10px 0; font-size: 10.2pt; }
.eq-wrap { display: flex; align-items: center; justify-content: space-between; margin: 8px 0; break-inside: avoid; }
.eq-main { flex: 1; text-align: center; overflow-x: visible; }
.eq-num { width: 48px; text-align: right; font-size: 10pt; color: #222; flex-shrink: 0; }
table { width: 100%; border-collapse: collapse; margin: 6px 0 10px 0; font-size: 9.2pt; break-inside: avoid; }
caption { caption-side: top; text-align: center; font-weight: bold; margin-bottom: 5px; font-size: 9.8pt; }
th, td { border: 0.6px solid #888; padding: 4px 5px; text-align: center; vertical-align: middle; }
th { background: #eef2f6; font-weight: bold; }
.tablenote, .eqnote { font-size: 9.5pt; color: #222; margin: 4px 0 8px 0; background: #fafafa; padding: 6px 8px; border: 1px solid #ddd; }
pre { font-family: Consolas, "Courier New", monospace; font-size: 8.4pt; background: #f6f6f6; border: 1px solid #ccc; padding: 8px; white-space: pre-wrap; word-break: break-all; margin: 8px 0; line-height: 1.35; text-align: left; }
.algo { border: 1px solid #555; background: #fcfcfc; padding: 9px 12px; margin: 10px 0; font-size: 9.8pt; white-space: pre-wrap; break-inside: avoid; }
.flow { margin: 12px 0; display: flex; flex-direction: column; align-items: center; gap: 4px; break-inside: avoid; }
.flow .step { border: 1.2px solid #2c4a70; background: #f4f7fb; padding: 6px 14px; text-align: center; width: 92%; font-size: 9.6pt; font-weight: bold; border-radius: 3px; white-space: pre-line; }
.flow .arr { color: #2c4a70; font-size: 13pt; line-height: 1; }
.katex { font-size: 0.95em; }
.refs p { text-indent: -2em; padding-left: 2em; margin: 4px 0; font-size: 9.6pt; }
"""

def render_text(s):
    # Replace $...$ with placeholders before HTML escaping
    parts = []
    def repl(m):
        idx = len(parts)
        tex = m.group(1)
        parts.append((tex, False))
        return f"@@M{idx}@@"
    s2 = re.sub(r"\$([^$]+)\$", repl, s)
    # handle multi-line math inside proof/paragraph strings written with $$...$$
    esc = html.escape(s2)
    esc = esc.replace("\n", "<br>")
    return esc, parts

def build_html(lang):
    zh = lang == "zh"
    html_blocks = []
    for b in B:
        t = b["t"]
        if t == "title":
            html_blocks.append(f'<div class="title">{html.escape(b[lang])}</div>')
        elif t == "author":
            lines = b[lang] if isinstance(b[lang], list) else [b[lang]]
            inner = f'<div class="aname">{html.escape(lines[0])}</div>' + "".join(f'<div class="aline">{html.escape(x)}</div>' for x in lines[1:])
            html_blocks.append(f'<div class="author">{inner}</div>')
        elif t in ("abstract", "keywords"):
            cls = "abstract" if t == "abstract" else "kw"
            lbl = ("<span class='lbl'>摘要：</span>" if zh else "<span class='lbl'>Abstract. </span>") if t == "abstract" else ""
            txt = b[lang]
            # inline math replacement
            esc, parts = render_text(txt)
            for i, (tex, _) in enumerate(parts):
                esc = esc.replace(f"@@M{i}@@", f'<span class="imath">{i}</span>')
            html_blocks.append(f'<div class="{cls}" data-inline-ids="{",".join(str(i) for i in range(len(parts)))}" data-raw-tex=\'{html.escape(json.dumps([p[0] for p in parts]))}\'>{lbl}{esc}</div>')
        else:
            # generic collection of text pieces to process later
            pass
    # Simpler unified pipeline: collect rendered segments with inline math slots and display math slots
    out = []
    math_jobs = []  # list of (placeholder, tex, display)

    def inline_tex_replace(text):
        # handles $$...$$ inside text too (convert to inline display span or block)
        segs = []
        def r_display(m):
            ph = f"@@DM{len(math_jobs)}@@"
            math_jobs.append((ph, m.group(1), True))
            return ph
        text2 = re.sub(r"\$\$([\s\S]+?)\$\$", r_display, text)
        def r_inline(m):
            ph = f"@@IM{len(math_jobs)}@@"
            math_jobs.append((ph, m.group(1), False))
            return ph
        text2 = re.sub(r"\$([^$]+)\$", r_inline, text2)
        esc = html.escape(text2).replace("\n", "<br>")
        return esc

    for b in B:
        t = b["t"]
        if t == "title":
            out.append(f'<div class="title">{html.escape(b[lang])}</div>')
        elif t == "author":
            lines = b[lang] if isinstance(b[lang], list) else [b[lang]]
            inner = f'<div class="aname">{html.escape(lines[0])}</div>' + "".join(f'<div class="aline">{html.escape(x)}</div>' for x in lines[1:])
            out.append(f'<div class="author">{inner}</div>')
        elif t == "abstract":
            lbl = "<span class='lbl'>摘要：</span>" if zh else "<span class='lbl'>Abstract. </span>"
            out.append(f'<div class="abstract">{lbl}{inline_tex_replace(b[lang])}</div>')
        elif t == "keywords":
            out.append(f'<div class="kw">{inline_tex_replace(b[lang])}</div>')
        elif t == "h1":
            out.append(f'<h1 id="{b["anchor"]}">{inline_tex_replace(b[lang])}</h1>')
        elif t == "h2":
            out.append(f'<h2>{inline_tex_replace(b[lang])}</h2>')
        elif t == "p":
            out.append(f'<p>{inline_tex_replace(b[lang])}</p>')
        elif t == "math":
            ph = f"@@DM{len(math_jobs)}@@"
            math_jobs.append((ph, b["tex"], True))
            out.append(f'<div class="eq-wrap"><div class="eq-main">{ph}</div><div class="eq-num">({b["num"]})</div></div>')
        elif t == "thm":
            k = b["kzh"] if zh else b["ken"]
            ttl = b["tzh"] if zh else b["ten"]
            body = b["bzh"] if zh else b["ben"]
            out.append(f'<div class="thm"><div class="head">{k} {b["num"]}（{inline_tex_replace(ttl)}）</div><div>{inline_tex_replace(body)}</div></div>' if zh else f'<div class="thm"><div class="head">{k} {b["num"]} ({inline_tex_replace(ttl)})</div><div>{inline_tex_replace(body)}</div></div>')
        elif t == "proof":
            out.append(f'<div class="proof">{inline_tex_replace(b[lang])}</div>')
        elif t == "table":
            cap = b["czh"] if zh else b["cen"]
            rows_html = []
            hdr = "".join(f"<th>{inline_tex_replace(h[0] if (isinstance(h, tuple) and zh) else (h[1] if isinstance(h, tuple) else h))}</th>" for h in b["headers"])
            for row in b["rows"]:
                tds = "".join(f"<td>{inline_tex_replace(c[0] if (isinstance(c, tuple) and zh) else (c[1] if isinstance(c, tuple) else c))}</td>" for c in row)
                rows_html.append(f"<tr>{tds}</tr>")
            out.append(f'<table><caption>{html.escape(cap)}</caption><thead><tr>{hdr}</tr></thead><tbody>{"".join(rows_html)}</tbody></table>')
        elif t == "tablenote":
            out.append(f'<div class="tablenote">{inline_tex_replace(b[lang])}</div>')
        elif t == "eqnote":
            out.append(f'<div class="eqnote">{inline_tex_replace(b[lang])}</div>')
        elif t == "code":
            out.append(f'<pre>{html.escape(b["txt"])}</pre>')
        elif t == "algo":
            # escape first, keep math placeholders processed through inline_tex_replace line by line
            out.append(f'<div class="algo">{inline_tex_replace(b[lang])}</div>')
        elif t == "flow":
            steps_html = []
            for zh_s, en_s in b["steps"]:
                steps_html.append(f'<div class="step">{html.escape(zh_s if zh else en_s)}</div><div class="arr">↓</div>')
            steps_html.pop()  # remove last arrow
            out.append(f'<div class="flow">{"".join(steps_html)}</div>')
        elif t == "refs":
            ps = "".join(f'<p>[{i}] {inline_tex_replace(item)}</p>' for i, item in enumerate(b["items"], 1))
            out.append(f'<div class="refs">{ps}</div>')

    return out, math_jobs

# Render all math jobs via Node KaTeX (deduplicated by (tex, display))
all_jobs = []
seen = {}
for lang in ("en", "zh"):
    _, jobs = build_html(lang)
    for _, tex, disp in jobs:
        key = (tex, disp)
        if key not in seen:
            seen[key] = True
            all_jobs.append(key)

open(os.path.join(OUT, "katex_jobs.json"), "w", encoding="utf-8").write(json.dumps([{"tex": t, "display": d} for t, d in all_jobs], ensure_ascii=False))
node_script = f"""
const fs = require('fs');
const katex = require('{KD.replace('/', '\\\\')}/katex.js'.replace(/\\\\\\\\/g, '/'));
const jobs = JSON.parse(fs.readFileSync('{OUT.replace('/', '\\\\')}/katex_jobs.json'.replace(/\\\\\\\\/g, '/'), 'utf-8'));
const out = jobs.map(j => {{
    try {{
        return {{ ok: true, html: katex.renderToString(j.tex, {{ displayMode: j.display, throwOnError: true, strict: 'ignore' }}) }};
    }} catch (e) {{
        return {{ ok: false, error: String(e), tex: j.tex }};
    }}
}});
fs.writeFileSync('{OUT.replace('/', '\\\\')}/katex_out.json'.replace(/\\\\\\\\/g, '/'), JSON.stringify(out, null, 2));
"""
open(os.path.join(OUT, "render_katex.js"), "w", encoding="utf-8").write(node_script)
subprocess.run(["node", os.path.join(OUT, "render_katex.js")], check=True)
rendered = json.loads(open(os.path.join(OUT, "katex_out.json"), encoding="utf-8").read())
errors = [r for r in rendered if not r["ok"]]
print("KaTeX jobs:", len(all_jobs), "errors:", len(errors))
for e in errors[:10]:
    print("ERR:", e["tex"][:120], "->", e["error"][:200])
if errors:
    raise SystemExit("Fix KaTeX errors before continuing")

kmap = {(all_jobs[i][0], all_jobs[i][1]): rendered[i]["html"] for i in range(len(all_jobs))}
for lang, fname in [("en", "paper_en.html"), ("zh", "paper_zh.html")]:
    blocks_html, jobs = build_html(lang)
    body = "\n".join(blocks_html)
    for ph, tex, disp in jobs:
        body = body.replace(ph, kmap[(tex, disp)])
    doc = f'<!DOCTYPE html><html lang="{"zh-CN" if lang=="zh" else "en"}"><head><meta charset="utf-8"><title>{"Q2524918 Paper ZH" if lang=="zh" else "Q2524918 Paper EN"}</title><link rel="stylesheet" href="assets/katex.min.css"><style>{CSS}</style></head><body class="{lang}">{body}</body></html>'
    open(os.path.join(OUT, fname), "w", encoding="utf-8").write(doc)
    print("wrote", fname, "bytes:", len(doc.encode("utf-8")))

