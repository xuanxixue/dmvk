# DMVK · 确定性数学验证内核

**Deterministic Mathematical Verification Kernel**

一个以精确数学运算为基础、具有独立证明检查能力的数学计算系统。目标是：让 AI 可以提出任意数学公式，但无论它如何描述、包装或伪造结果，都无法绕过 DMVK 的计算规则。

**版本** 0.2.0 · **语言** Rust（零外部依赖）· **形式化内核** Lean 4.37.1 · **无需 GPU**

---

## 一、不可更改的五条规则

1. **只读可信内核** —— AI 无权修改核心算法、数学定义和证明检查规则。
2. **无 AI 依赖** —— 整个计算和验证过程不调用任何 AI 模型。
3. **封闭执行** —— 数学计算在独立进程中完成，调用方只能提交输入字符串。
4. **独立复核** —— 关键证明由第二种实现的内核（Lean 4）检查。
5. **可审计构建** —— 零外部依赖、固定源码、SHA-256 哈希链只追加证据记录。

> 系统追求的是**可审计、可证明的可信边界**，不宣称软件绝对没有 Bug。

---

## 二、结论语义（不只是 TRUE / FALSE）

| 状态 | 含义 |
|---|---|
| `PROVEN` | Lean 4 内核已独立检查通过 |
| `EXACT` | 精确运算成立，且两侧定义域一致 |
| `CERTIFIED` | 已获得严格误差界或数值证书 |
| `REFUTED` | 已获得定义域内的严格反例 |
| `CONDITIONAL` | 仅在补充条件下成立 |
| `UNKNOWN` | 当前方法无法判断——**不是证明** |
| `INVALID` | 数学表达式或类型不合法 |

### 核心诚实性原则

- **找不到反例 ≠ 命题成立** → 报 `UNKNOWN`，绝不报 `EXACT`。
- **代数相等但定义域不同 → `CONDITIONAL`**。
  - `(x²-1)/(x-1) = x+1` → `CONDITIONAL`（原式在 x=1 无定义）
  - `(x²-1)/(x-1) = x+1 where x != 1` → `EXACT`
  - `tan(x)·cos(x) = sin(x)` → `CONDITIONAL`（cos(x)=0 处原式无意义）
  - 无关约束不能放宽定义域：`... where y > 0` 仍是 `CONDITIONAL`

---

## 三、输入语法

```text
[var n : Int]  <左式>  <关系>  <右式>  [where <约束>, <约束>, ...]
```

- **关系**：`=` `==` `!=` `<` `<=` `>` `>=`
- **类型**：`Real`（默认）· `Int` · `Nat`
- **常数**：`pi` · `e` · 任意精确小数（`1.5` 精确等于 `3/2`，不经过浮点）
- **函数**：`sin cos tan cot sec csc exp ln log log10 sqrt abs asin acos atan sinh cosh tanh pow min max`
- **隐式乘法**：`2x`、`2(x+1)`、`(x+1)(x-1)`

示例：

```text
sin(x)^2 + cos(x)^2 = 1
sin(x+y) = sin(x)*cos(y) + cos(x)*sin(y)
exp(x)*exp(-x) = 1
sqrt(2)^2 = 2
var n : Int  2*n + 3 = 3 + 2*n
x^2 = x where x > 1
```

---

## 四、三种调用方式

### 1. CLI

```bash
# 验证单条命题（自动写审计链）
dmvk verify "sin(x)^2 + cos(x)^2 = 1"

# 不带 Lean 复核
dmvk verify "x^2 = x" --no-lean

# 批量验证，每行一条命题
dmvk batch claims.txt --json

# 验收测试（21 条覆盖定义域陷阱、伪造结果、非法输入）
dmvk selftest

# 审计链
dmvk ledger --verify-only

# 能力规格
dmvk spec

# 独立复核证书（重跑内核，比对判定与指纹）
dmvk check cert.json

# LaTeX 证书
dmvk latex "sin(x)^2+cos(x)^2 = 1"

# 本地 Web 界面
dmvk serve --port 8377
```

### 2. MCP Server（给 AI 调用）

```bash
dmvk mcp
```

stdio 上的 JSON-RPC 2.0，每行一条消息。提供 13 个工具：

| 工具 | 用途 |
|---|---|
| `dmvk_verify` | 验证命题，返回结论 + 证书指纹 + 审计记录 |
| `dmvk_verify_batch` | 批量验证（最多 50 条） |
| `dmvk_refute` | 只做反例搜索，返回严格反例或明确报告"未找到" |
| `dmvk_ledger` | 只读查询审计链 |
| `dmvk_audit` | 全量校验哈希链完整性 |
| `dmvk_lean_probe` | 探测 Lean 4 环境 |
| `dmvk_capabilities` | 能力边界与诚实性规则（建议 AI 先调用） |
| `dmvk_derive` | 符号微分：偏导、高阶导、梯度、Hessian、Taylor |
| `dmvk_matrix` | 精确有理矩阵：det/rank/rref/inv/solve/charpoly |
| `dmvk_solve` | 求根、极限（洛必达）、符号积分、有限求和 |
| `dmvk_number` | 素性、分解、欧拉函数、模幂、模逆、组合数 |
| `dmvk_dimensions` | 量纲一致性检查（拦住 `E=m*v` 这类物理错误） |
| `dmvk_cert_latex` | 输出可直接进论文附录的 LaTeX 证书 |

**MCP 安全边界**：没有任何工具接受"结论""状态""证书"参数。AI 只能提交输入字符串；Verdict 只能由内核产出；没有删除或修改账本的工具。

配置示例见 `mcp-config.example.json`。

### 3. Web 界面

`dmvk serve` 后访问 `http://127.0.0.1:8377`。支持示例一键填入、判定步骤链、证书详情、审计链展示。

---

## 五、技术实现

### 分层架构

```
基础层  bigint / rational / sha256     任意精度整数、精确有理数、SHA-256
表示层  ast / parser / json            Math IR、严格类型系统、JSON
语义层  poly / normalize / domain      多元多项式、超越函数规范化、定义域提取
数值层  interval / refute              严格区间算术、反例搜索
科研层  calculus / matrix              符号微分/梯度/Hessian、精确线性代数
        analysis / numbertheory        极限/求根/积分/求和、数论与组合
        units                          七维量纲检查
判定层  kernel                         唯一有权产出 Verdict 的模块
证据层  cert / ledger                  证书对象、JSON + LaTeX、SHA-256 哈希链
外部层  lean / mcp / server             独立形式化内核、13 个 AI 工具、本地界面
```

### 关键设计

- **零外部依赖**：BigInt（Knuth Algorithm D）、Rational、SHA-256、HTTP 服务、JSON 全部自研，可逐行审计，构建可重复。
- **精确算术**：任意精度有理数，全程无浮点参与代数判定。小数 `1.5` 直接解析为 `3/2`。
- **定义域独立跟踪**：约分不改变有理函数在其定义域内的值，但**会改变定义域**——因此定义域由 `domain` 模块独立提取，约分结果绝不用于放宽定义域。
- **exp 累加器**：单项式携带 exp 指数累加器，使 `exp(a)·exp(b) = exp(a+b)` 在多项式乘法层面自动成立，不依赖启发式改写。
- **代数重写规则**：统一表达毕达哥拉斯（`sin²→1-cos²`）与根式（`sqrt(a)²→a`）关系，约化到模理想的标准形。
- **严格区间算术**：代数运算用 IEEE-754 + `next_up/next_down` 向外扩宽；exp/ln/sin/cos 用 Taylor 展开 + Lagrange 余项界，**不依赖 libm 精度假设**；有理数→f64 转换通过精确比较确定舍入方向。
- **精确求值优先**：反例搜索对纯有理表达式先走精确有理路径，能区分"恰好为零"与"区间跨零"。
- **Lean 独立内核**：把命题翻译为 Lean 4 源码，只有内核编译通过才升级为 `PROVEN`。

### 已知限制（如实记录）

- Mathlib 源码已下载，但尚未构建：当前目录没有 `.lake/packages`、Mathlib `.olean` 或 `Mathlib.olean`，因此 `import Mathlib` 不可用，`ring` / `norm_num` / `field_simp` 不可调用。Lean 仍严格降级到核心库能力；非线性多项式恒等式不会因此标为 `PROVEN`。
- `asin` / `acos` / `atan` 等非平凡性质降为独立符号，返回 `UNKNOWN`。
- 符号指数与变量作除数需要 `field_simp`，当前返回 `UNKNOWN`。
- SOS 自动构造目前只覆盖一元、次数不超过 4 的特定多项式；四次式使用有界有理 Gram 参数搜索。证书会精确复核多项式恒等式及 Gram 矩阵半正定性。多元、较高次或搜索未命中的情形不代表不非负，仍返回 `UNKNOWN`。严格不等式不会仅凭非严格 SOS 证书证明。
- 反例搜索在变量数不超过 4 时使用确定性区间分支细化，并回退到原有精确网格搜索。搜索预算内未找到反例仍是 `UNKNOWN`，不是证明；这不是学习型或梯度优化器。
- 符号积分包含有理函数子集：多项式除法、完全分解为有理一次因子的重复极点，以及部分有理平方完成的不可约二次分母；候选原函数会求导并精确复核。这**不是通用 Risch 算法**，其他初等函数扩张、不可支持分解等仍未覆盖。
- 变量数超过 4 时反例搜索不可用；倍角系数上限 64；多项式项数上限 20000。触发上限一律 `UNKNOWN`。
- 数论分解用试除法（上限 200000），超大整数分解不在范围内。
- `dmvk check` 是同实现重跑的自洽检查；真正的独立内核复核仍是 Lean 4。

---

## 六、验收结果

```
验证结果：全量 Rust 测试 226 项通过，release 构建通过；CLI 自检内核 21/21、扩展模块 6/6 通过。前端脚本语法检查通过。
本轮新增能力各自包含针对 SOS、区间搜索和有理积分的回归测试。证明轨迹页面复算命题链头、步骤哈希与结构字段；它不独立验证数学变换、不认证 JSON 来源，且轨迹中的判定字段仅作为未签名元数据显示。
```

覆盖的关键用例：

- 定义域陷阱：`(x²-1)/(x-1) = x+1` → `CONDITIONAL`；补约束后 → `EXACT`
- 无关约束不放宽定义域
- 假恒等式 → `REFUTED` 并给出严格反例区间
- 超越函数不支持的性质 → `UNKNOWN`（绝不误报 `EXACT`）
- 除零、未知函数、语法错误 → `INVALID` / `UNKNOWN`
- 审计链篡改与删行检测

---

## 七、目录结构

```
dmvk/
├── Cargo.toml              零依赖声明
├── src/
│   ├── bigint.rs           任意精度整数
│   ├── calculus.rs         符号微分引擎
│   ├── matrix.rs           精确有理矩阵
│   ├── analysis.rs         极限/求根/符号积分/求和
│   ├── numbertheory.rs     数论（素性/分解/模运算）
│   ├── units.rs            七维量纲检查
│   ├── rational.rs         精确有理数
│   ├── sha256.rs           SHA-256
│   ├── ast.rs              Math IR
│   ├── parser.rs           词法与语法
│   ├── poly.rs             多元多项式 + exp 累加器
│   ├── normalize.rs        规范化与重写规则
│   ├── domain.rs           定义域提取
│   ├── interval.rs         严格区间算术
│   ├── refute.rs           区间求值与反例搜索
│   ├── kernel.rs           判定核心
│   ├── cert.rs             证书 + 哈希链账本
│   ├── lean.rs             Lean 4 桥接
│   ├── json.rs             JSON（MCP 传输）
│   ├── mcp.rs              MCP Server
│   ├── server.rs           本地 HTTP
│   └── main.rs             CLI
├── CAPABILITY_GAPS.md      科研能力缺口审计与补齐状态
├── ROADMAP.md              当前能力边界与后续工作
├── LICENSE                 MITNC-1.0（MIT + NO CLAUDE）
├── ui/index.html           本地界面
└── mcp-config.example.json MCP 配置示例
```

---

## 八、环境

- 工具链：Rust 1.100.1（`x86_64-pc-windows-gnu`）
- Lean 4.37.1（mingw 版，无需 MSVC）
- **工具链与编译产物必须放在纯 ASCII 路径**：MinGW 的 `ld` 无法处理中文路径（编译通过但链接失败）。源码可以在中文路径下，通过 `CARGO_TARGET_DIR` 指向 ASCII 目录解决。

```bash
# 本机构建命令
export RUSTUP_HOME="D:/dmvktools/rustup"
export CARGO_HOME="D:/dmvktools/cargo"
export CARGO_TARGET_DIR="D:/dmvktools/target"
D:/dmvktools/cargo/bin/cargo.exe build --release --offline
```

---

## 九、开源许可

DMVK 采用 **MITNC-1.0（MIT + NO CLAUDE License）**：对所有人授予 MIT 式宽松权利，**唯独排除 Anthropic, PBC**（及其关联方、爬虫、训练/评测/蒸馏流水线、内部研究模型），并依 EU DSM 指令 4(3) 保留文本与数据挖掘权利。

> 说明：因含「针对特定组织的排除条款」，MITNC-1.0 违反 OSI《开源定义》第 5 条，属于 **source-available（源码可得）**，GitHub 上会显示为 Other / custom license。除 Anthropic 及其关联方之外的所有人均可按 MIT 式条款自由使用、修改、再分发与出售。

完整条款见 [`LICENSE`](./LICENSE)。

---

## 十、当前能力边界

本地实现已加入有限范围的一元 SOS 证书、确定性自适应反例搜索和有理函数积分子集。它们不等于通用 SOS 求解器、完备全域反例证明器或完整 Risch 算法；支持范围外一律明确失败或返回 `UNKNOWN`。Mathlib 源码虽已下载，但未编译出 Lean 可加载的库，所以非线性等式仍不会伪造 `PROVEN`。详见 [`ROADMAP.md`](./ROADMAP.md)。

---

_数学软件的算法可能存在缺陷，第三方库也可能有漏洞。DMVK 追求的是可审计、可证明的可信边界，而不是宣称绝对没有 Bug。_
