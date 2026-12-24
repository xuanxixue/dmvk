# DMVK 能力核对表

本表按当前源码实现整理，区分已有模块、有限范围功能与尚未完成的工作。它不把某一子集的实现描述成全领域能力。

| 项目 | 当前状态 | 代码位置 / 边界 |
|---|---|---|
| 精确算术与代数判定 | 已实现 | `bigint.rs`、`rational.rs`、`poly.rs`、`kernel.rs`；规模限制触发时保守返回 |
| 定义域检查 | 已实现 | `domain.rs`；约分不放宽原表达式定义域 |
| 严格数值界与反例 | 已实现 | `interval.rs`、`refute.rs`；有限维数和预算 |
| 自适应反例搜索 | 有限实现 | 区间分支细化、精确候选复核，并回退网格搜索；没有反例仍为 `UNKNOWN` |
| SOS 非负性证明 | 有限实现 | `sos.rs` + `kernel.rs`；内核自动尝试精确平方完成，包含多变量二次式及部分稀疏高次式；另可独立验证多变量外部 Gram 证书（基大小最多 64）。自动搜索不完备，失败不表示该多项式不是非负 |
| 带约束 Positivstellensatz 证书 | 已接入精确复核与 Lean 背书 | `psatz.rs`；支持 `>=/<=` 目标与 `where` 非负/等式约束的多乘子块（含约束乘积 `mult=[i,j]`）与等式乘子 `H_k·E_k`；精确有理 Schur 补 PSD + 恒等式零浮点复核给 `CERTIFIED`；`psatz-lean` 经精确 LDLᵀ 平方分解导出 Lean 定理并由内核验证（无 `sorryAx`）给 `PROVEN`。证书搜索本身在外部完成，非内核完备构造器 |
| 符号微分 | 已实现 | `calculus.rs`；支持偏导、高阶导、梯度、Hessian 和 Taylor 展开 |
| 精确线性代数 | 已实现 | `matrix.rs`；RREF、行列式、秩、逆、方程组、特征多项式 |
| 极限、求根与有限求和 | 有限实现 | `analysis.rs`、`matrix.rs`；仅覆盖实现的规则与求根范围 |
| 符号积分 | 有限实现 | `analysis.rs`、`risch.rs`；基本函数规则与有理系数单变量有理函数子集。除有限次线性/二次因子外，也支持不需因式分解的精确对数导数 `c·P'/P`；不是通用 Risch 算法 |
| 数论与组合 | 有限实现 | `numbertheory.rs`；大整数分解等受算法上限约束 |
| 量纲检查 | 已实现 | `units.rs`；当前单位体系与表达式规则见模块说明 |
| 证书、审计链与 LaTeX | 已实现 | `cert.rs`；证书内容与结论仍需结合对应判定规则解释 |
| Proof Trace Engine | 有限实现 | `prooftrace.rs`；一般轨迹可作哈希/结构检查；无约束多项式关系与一阶多项式求导轨迹可确定性重放；非恒定不等式和其他数学轨迹不支持 |
| Proof Visualization | 部分实现 | `ui/index.html`、`ui/proof_explorer.html`；展示步骤依赖 DAG、常见算术表达式树和播放视图。统一页面可显示服务端的有限数学重放结果；独立旧页面只校验导入 JSON 的哈希/结构 |
| Lean 独立复核 | 有限实现 | `lean.rs`；只对实际生成且 Lean 内核编译通过的命题标 `PROVEN` |
| Mathlib | 本地已构建并通过导入探测 | Lean 4.37.1、Mathlib 4.37.1；官方缓存 9,211 个文件已下载；Lake 导入和 DMVK 自身导入探测均通过 |
| Mathlib Integration | 已接入并验收 | `lean.rs` 从 Lake 项目解析主库及依赖 `.olean` 根；Mathlib `ring` 已通过非线性恒等式端到端验证并产生 `PROVEN`；能力接口按运行时导入结果报告 |
| Web / MCP / CLI | 已接入并完成本轮回归 | `server.rs`、`mcp.rs`、`main.rs`；CLI 与 MCP 积分证书、CLI 与 HTTP SOS 证书生成/复核均通过；HTTP 健康、积分证书复核、轨迹重放及 V1 计算器旧入口均通过；统一首页校验器新增 SOS 与积分证书两个内核接口入口 |

Mathlib 固定版本与缓存安装在本机 `D:/dmvktools/mathlib4-4.37.1`。第一次 DMVK 探测暴露出路径解析错误：源码项目根目录被误当成编译搜索根，遮住 `.lake/build/lib/lean/Mathlib.olean`。修复后，`import Mathlib`、Mathlib `ring` 示例及 DMVK 生成的非线性恒等式证明均通过；离线/其他机器若没有配置相同的 Lean 与 Mathlib 构建，策略会自动降级。

后续在本机（Windows）发现：默认全量 `import Mathlib` 会因一次性映射大量 `.olean` 导致 `failed to allocate ... .olean` 并使 `mathlib_available()` 静默降级为核心库。为此 `lean.rs` 改为**窄导入**（默认仅导入 `Mathlib.Basic.Real.Basic`、`Mathlib.Tactic.Ring`、`Mathlib.Tactic.NormNum`、`Mathlib.Tactic.Linarith`、`Mathlib.Tactic.FieldSimp`，命题含 `sin/cos` 时追加三角模块），可用 `DMVK_MATHLIB_IMPORTS`（逗号/分号/空白分隔模块名）显式覆盖，或 `DMVK_MATHLIB_FULL=1` 强制回全量导入。每次证明只在单个 Lean 进程内运行策略组合（避免逐策略反复起进程），`where` 约束会翻译为定理前提 binder，并支持实数变量除法与 `sin/cos` 翻译；所有 Lean 进程通过全局互斥锁串行执行以保护 Windows commit/handle 预算。

### 带约束 Positivstellensatz 证书（psatz-v1）

CLI 新增两个入口（HTTP/MCP 暂未同步挂载）：
- `dmvk psatz-check "<命题>" <证书.json>`：先做精确有理验证，通过后输出 `CERTIFIED`。
- `dmvk psatz-lean "<命题>" <证书.json> [--out f.lean]`：先通过上述精确验证，再用精确有理 LDLᵀ（带非零主元行列同步置换）把每个 Gram 块分解为 `Σ d_k q_k²`（`d_k > 0`），生成 `mul_nonneg`/`sq_nonneg` 证明项与分块 `ring` 恒等式桥接，调用 Lean 内核编译并审计 `#print axioms`（含 `sorryAx` 或编译报错一律拒绝）。通过则输出 `PROVEN`，指定 `--out` 时保存 `.lean` 源码。导出文件默认设 `maxRecDepth 200000`、`maxHeartbeats 4000000`。

证书 JSON 格式：
- 顶层 `{"schema":"psatz-v1", "vars":["u","v","w"], "blocks":[...], "eq_mults":[...]}`。
- **`vars` 强烈建议显式提供**：内部 `VarTable` 槽位取决于变量在命题字符串中首次出现的顺序（例如首项是 `2*w` 时内部顺序是 `w,v,u` 而非 `u,v,w`），`vars` 把 `basis`/`exp` 的每一维按变量名映射到正确槽位，避免坐标错位。不提供时按内部槽位顺序解释。
- `blocks[i]`：`mult` 为非负约束在 `where` 中的 0-based 下标数组（空数组 `[]` 表示纯 SOS 乘子 1，多元素如 `[1,2]` 表示乘积约束 `g_1*g_2`；**不允许引用 `=` 型等式约束下标**）；`basis` 为普通单项式指数数组（每项维度数等于自由变量数，去重，大小 `1..=64`）；`gram` 为对应维数的精确有理字符串方阵（只接受整数字符串或 `a/b`，**拒绝浮点小数字符串**），须通过精确 Schur 补 PSD 检验。
- `eq_mults[j]`：`constraint` 为 `=` 型等式约束下标，`terms` 为 `[{"exp":[...],"coeff":"..."}]`（自由系数多项式 `H`），恒等式为 `P = Σ_b mult_b·(vᵀG_b v) + Σ_j H_j·E_j`。
- 边界：目标关系仅支持 `>=` 与 `<=`；`where` 中的 `>`/`<` 归入非负乘子源（闭半代数集语义，非严格正性证书）；不支持 `!=` 约束；分式命题需先由外部通分转为多项式（或像 `research/ineq_001` 中那样在 Lean 内补一个 `field_simp`+`ring` 的分式桥接定理）；多 Gram 块精确复核结果目前属于 `psatz` 独立通道，不回写 `kernel.rs` 的单命题自动 `CERTIFIED` 流程。

## 重点能力的准确解释

### SOS

`kernel.rs` 对普通多项式非严格不等式调用 `sos::prove_nonneg`；成功后返回 `CERTIFIED`。自动构造器以精确有理数执行确定性平方完成，包含多变量二次式，并尝试部分稀疏高次式；失败表示没有找到证书，不表示多项式变号，也不表示多项式不可能是 SOS。

另有独立的 `verify_gram_certificate` 和 `verify_gram_json` 接口，可校验外部提供的多变量 Gram 矩阵：重新展开并精确比对多项式系数，再用精确 Schur 补检查半正定性；基大小上限为 64。CLI `dmvk sos` 与 HTTP `/sos` 可生成证书，`sos-check` 与 `/sos/check` 可复核外部证书。该验证器不是完备自动求解器；内核不会据非严格 SOS 证书证明严格不等式。

### 自适应反例搜索

搜索使用区间分支细化有限初始盒，再尝试合法候选点；整数和自然数赋值遵守类型，候选点会重新检查约束、定义域和命题。找到严格违反见证才输出 `REFUTED`。预算耗尽、搜索不支持或未找到见证都不能升级成正面证明。

### 符号积分

`analysis::integrate` 先应用基本函数规则，再调用 `risch.rs` 的有理函数子集。后者支持多项式部分、重复有理一次因子、平方完成后可由有理数表示尺度的单次/重复不可约二次因子，并先直接识别 `c·P'/P` 为 `c·ln|P|`，因此该特例不需要分解 `P`；其他有理分母因子的发现仍有次数上限，无法完全分解或出现不支持的代数常数时会报错。

`analysis::integrate_certified` 返回 `IntegrationCertificate`，可重复执行精确求导与等价性复核；基本初等规则现在支持有理仿射参数的 `sin`、`cos`、`exp`、`sinh`、`cosh`。CLI `integrate`、MCP `dmvk_solve(op=integrate)` 和 HTTP `/integrate` 均提供该对象，CLI/HTTP 也提供再次复核入口。该实现不处理一般指数、对数、三角扩张或高次不可约因子，也不具备通用 Risch 算法的完备性。

### Proof Trace 与可视化

`replay_verify` 只检查链头、步骤哈希、编号、依赖引用及相邻步骤衔接，不检查数学规则。`verified_replay` 对四步无约束多项式关系从命题重新计算并核对步骤；差为常数时支持六类关系的真/假重放，差为非恒定多项式时只对等式作恒等式重放。此外，一阶多项式求导轨迹可由微分内核重新计算并核对两步记录，允许非零常数分母；它是可重放的计算记录，不是证明对象。非恒定不等式、带约束命题、积分和超出该多项式片段的微分轨迹仍不在覆盖范围内。重放结果不改写轨迹中的 Verdict；非零差也不构成具体反例。

界面依赖图按轨迹中的 `parent_steps` 展示步骤关系，表达式树解析常见算术符号、函数调用和隐式乘法；不能解析的文本会原样显示。统一首页通过 `/trace` 获取服务器端的有限数学重放状态；导入轨迹的页面只在浏览器中检查哈希链和结构。可视化不独立验证数学变换，也不认证 JSON 来源或其中记录的 Verdict。

## 发布前仍需核验

- 最新库单元测试 `cargo test --release --lib` 共 281 个（含 `psatz` 精确复核/拒绝规则/LDLᵀ 自检与显式 `vars` 重排测试）；其中 `lean::tests` 与 `psatz` 的真外部 Lean 测试需设置 `DMVK_LEAN` 与 `DMVK_MATHLIB`（未设 `DMVK_LEAN` 时个别 Lean 测试会直接 panic 提示未找到 lean，而非代码回归）。GNU 链接器在中文工作路径下无法链接，源码构建与测试使用英文路径 `D:/dmvktools/dmvk-src`；
- Mathlib 4.37.1 导入检查、DMVK `lean` 探测以及 `x^2 + 2*x + 1 = (x+1)^2` 的 `PROVEN` 端到端流程已通过；
- CLI 求导轨迹 JSON 导出/重放与错误退出码、HTTP 健康及求导重放，以及 V1 `/calculator.html`、`/proof_explorer.html` 兼容入口已回归通过；既有 CLI/MCP 积分证书和 CLI/HTTP SOS 证书回归记录仍有效；
- V1 页面差异审计已完成：物理公式 12/12、数学工具 6/6、校验工具 3/3、资源 21/21 均迁移到首页；公式/资源数据、端口与校验接口一致，数值求导、梯形积分、二分求根和显示精度保持一致。旧计算器与步骤浏览页面也可分别通过 `/calculator.html`、`/proof_explorer.html` 直接打开；
- 通用 Risch、完备 SOS 自动构造和通用数学证明轨迹重放仍未完成；
- 发布说明明确列出子集边界和测试环境。
