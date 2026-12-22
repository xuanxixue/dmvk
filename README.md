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
`/calculator` 和 `/proof` 保留为合并首页的标签入口；`/calculator.html` 与 `/proof_explorer.html` 可直接打开各自的独立页面，兼容 V1 页面入口。
证明轨迹视图还提供按 `parent_steps` 绘制的步骤依赖图，以及对常见算术表达式生成的只读结构树。统一首页通过 `/trace` 显示服务端支持范围内的数学重放结果；独立 `proof_explorer.html` 对导入 JSON 只做结构和哈希链检查。两种视图都不会独立证明数学变换或认证轨迹来源。
本地 HTTP 还提供 `POST /integrate` 与 `/integrate/check`（生成及复核积分证书）、`POST /sos` 与 `/sos/check`（生成及复核精确 Gram 证书）。请求分别使用 `input`/`variable` 与 `input`/`certificate` JSON 字段；只接受明确支持范围内的表达式/命题。
`POST /mcp` 提供 MCP over HTTP（JSON-RPC 2.0，单条或批量均可），与 stdio MCP 复用同一 dispatch，暴露 13 个工具；所有响应带 CORS 头，支持浏览器端 MCP 客户端直连。
`DMVK_BIND` 环境变量控制监听地址（默认 `127.0.0.1`，容器内设 `0.0.0.0`）；`PORT` 环境变量可指定端口（优先级低于 `--port`）。

### 4. 在线部署（ModelScope 创空间）

| 用途 | 地址 |
|---|---|
| 创空间主页 | https://www.modelscope.cn/studios/xuanxixue/dmvk |
| 应用直接访问 | https://xuanxixue-dmvk.ms.show |
| API 专用域名（脚本调用） | https://studio-xuanxixue-dmvk.api-inference.modelscope.net |

Docker 类型创空间（端口 7860）部署本项目，服务同时提供网页工作台、HTTP API 与 MCP 端点。部署文件见 [`deploy/studio/`](./deploy/studio/)。

> 平台网关行为：`.ms.show` 域名用默认 `curl` 访问 API 路径会返回 403，需带浏览器 UA/Accept，或改用 `api-inference` 专用域名并携带 `Authorization: Bearer <ModelScope Token>`。
> 创空间镜像不含 Lean 与 Mathlib（体积远超容器限制），因此线上判定会如实降级为 `EXACT` / `CONDITIONAL` / `REFUTED` / `UNKNOWN` / `INVALID`，**不会伪造 `PROVEN`**；含 Lean 的完整版能力见本地部署。

MCP 客户端配置：

```json
{
  "mcpServers": {
    "dmvk": {
      "type": "http",
      "url": "https://studio-xuanxixue-dmvk.api-inference.modelscope.net/mcp",
      "headers": { "Authorization": "Bearer <你的 ModelScope Access Token>" }
    }
  }
}
```
统一首页「校验器」标签已内置两个调用真实内核的入口：**SOS 非负性证书**（输入 `x^2 + 2*x + 1 >= 0` 等无约束不等式，调用 `/sos` 并展示 Gram 基与证书描述）与**符号积分证书**（输入被积表达式与变量，调用 `/integrate` 并展示原函数与求导复核结果）。两者均在离线时提示启动 `dmvk serve`，不做本地伪造。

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

- Mathlib 4.37.1 已在本机安装并通过实际导入探测。DMVK 从 Lake 项目解析 Mathlib 和依赖包的构建目录；Mathlib 策略只在 `import Mathlib` 编译成功时启用。端到端测试已用 Mathlib `ring` 复核 `x^2 + 2*x + 1 = (x+1)^2` 并得到 `PROVEN`。其他机器需提供匹配版本的 Lean/Mathlib 构建，未通过探测时会降级。
- Proof Trace 有两种检查：`replay_verify` 检查哈希链和结构；`verified_replay` 对四步、无约束的多项式关系重算差值并核对步骤，另可重算一阶多项式求导轨迹（含非零常数分母）。常数差支持六种关系的真/假重放；非恒定多项式只支持等式恒等式重放。其他轨迹类型仍不支持数学重放；求导轨迹只是计算记录，不带命题 Verdict，也不是 Lean 证明对象。重算出非零差不构成具体反例，也不授权 `REFUTED`。
- `asin` / `acos` / `atan` 等非平凡性质降为独立符号，返回 `UNKNOWN`。
- 符号指数与变量作除数需要 `field_simp`，当前返回 `UNKNOWN`。
- SOS 自动构造使用精确有理平方完成，覆盖多变量二次式以及部分稀疏高次式；构造失败不表示多项式变号，内核仍返回 `UNKNOWN`。`verify_gram_certificate` / `verify_gram_json` 还可独立复核外部多变量 Gram 证书：重新展开系数并用精确 Schur 补检查半正定性，基大小上限为 64。HTTP `/sos` 可生成 Gram 证书，`/sos/check` 可复核导入证书；CLI 提供 `sos` / `sos-check`。该验证器不是完备自动求解器。严格不等式不会仅凭非严格 SOS 证书证明。
- 反例搜索在变量数不超过 4 时使用确定性区间分支细化，并回退到原有精确网格搜索。搜索预算内未找到反例仍是 `UNKNOWN`，不是证明；这不是学习型或梯度优化器。
- 符号积分包含基本初等函数规则与有理函数子集：多项式除法、重复有理一次因子，以及在平方完成可由有理数表示时的单次/重复不可约二次因子；另直接识别任意次数多项式上的对数导数 `c*P'/P`，不要求分解该分母。其他有理分母无法在受限因子器中完全分解时会拒绝。候选原函数会求导并精确复核，CLI、MCP 与 HTTP 均返回可复核的 `IntegrationCertificate`。这**不是通用 Risch 算法**，一般指数、对数、三角扩张和更高次不可约因子的非对数导数部分仍未覆盖。
- 变量数超过 4 时反例搜索不可用；倍角系数上限 64；多项式项数上限 20000。触发上限一律 `UNKNOWN`。
- 数论分解用试除法（上限 200000），超大整数分解不在范围内。
- `dmvk check` 是同实现重跑的自洽检查；真正的独立内核复核仍是 Lean 4。

---

## 六、验收结果

```
验证结果：最新整合工作树 `cargo test --all-targets` 通过 276/276，release 构建通过；CLI 自检 21/21 核心和 6/6 扩展通过。Mathlib 4.37.1 导入与 DMVK 非线性 `ring`/`PROVEN` 流程通过。求导轨迹 JSON 导出/数学重放和拒绝输入退出码通过；HTTP 健康、求导轨迹重放及 V1 计算器/旧证明浏览页入口通过。新三次多项式对数导数也已由 CLI 生成并复核积分证书。GNU 链接器不能处理中文工作路径，构建与测试在英文临时副本中执行。通用 Risch 算法、完备 SOS 自动构造和通用轨迹重放仍未完成。
本轮新增测试覆盖 SOS、区间搜索、有理积分证书、一阶多项式求导重放、常数关系轨迹重放、反例约束复核和 Mathlib 集成，包括确认非零差不会被报告成反例。轨迹中的 Verdict 字段仍是未签名元数据；哈希链不认证 JSON 来源。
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

本地实现已加入有限范围的 SOS 自动证书与外部 Gram 证书复核、确定性自适应反例搜索和有理函数积分子集。它们不等于通用 SOS 求解器、完备全域反例证明器或完整 Risch 算法；支持范围外一律明确失败或返回 `UNKNOWN`。Mathlib 4.37.1 已可加载，支持的非线性多项式证明会经 Lean 内核复核；这不代表所有非线性命题均可形式化。详见 [`ROADMAP.md`](./ROADMAP.md)。

---

_数学软件的算法可能存在缺陷，第三方库也可能有漏洞。DMVK 追求的是可审计、可证明的可信边界，而不是宣称绝对没有 Bug。_
