# DMVK · 确定性数学验证内核（ModelScope 创空间）

> **Deterministic Mathematical Verification Kernel** —— 一个以精确数学运算为基础、可被外部调用的形式化验证服务。

AI 可以提出任意数学公式，但无论它如何描述、包装或伪造结果，都无法绕过 DMVK 的计算规则：
**AI 只能提交输入字符串，Verdict 只能由内核产出。**

---

## 一、三种使用方式

### 1. 网页直接使用

打开创空间页面即可使用完整工作台：判定内核、证明轨迹、计算器、物理公式、工具箱、校验器、资源库（七个标签页同一入口）。

### 2. HTTP API 调用

服务地址：`https://xuanxixue-dmvk.ms.show`（应用域名）
脚本调用推荐使用 API 专用域名：`https://studio-xuanxixue-dmvk.api-inference.modelscope.net`

| 方法 | 路径 | 说明 |
|---|---|---|
| GET | `/health` | 内核版本、Lean 可用性、审计记录数 |
| GET | `/ledger` | 只追加审计链（含哈希链校验结果） |
| POST | `/verify` | 判定命题真伪，返回七种 Verdict 之一与证书 |
| POST | `/trace` | 生成可重放的推导轨迹（计算轨迹 / 证明轨迹） |
| POST | `/sos` | 生成精确 SOS 非负性证书（Gram 矩阵） |
| POST | `/sos/check` | 复核外部 Gram 证书 |
| POST | `/integrate` | 符号积分并给出可复核证书 |
| POST | `/integrate/check` | 复核积分证书（求导等价比对） |
| POST | `/mcp` | MCP over HTTP（JSON-RPC 2.0） |
| GET | `/` | 统一工作台界面 |

请求体统一为 JSON，字段名固定：

```bash
curl -s https://studio-xuanxixue-dmvk.api-inference.modelscope.net/verify \
  -H "Authorization: Bearer $MODELSCOPE_TOKEN" \
  -H "Content-Type: application/json" \
  -d '{"input":"sin(x)^2 + cos(x)^2 = 1"}'
```

```json
{
  "verdict": "EXACT",
  "headline": "差在多项式环中约化为零，且两侧定义域一致",
  "cert": { "...": "证书与指纹" },
  "record": { "...": "审计记录" }
}
```

### 3. MCP 调用（JSON-RPC 2.0 over HTTP）

MCP 端点：`POST /mcp`，与本地 stdio MCP 使用同一套 dispatch，提供 13 个工具：

`dmvk_verify`、`dmvk_verify_batch`、`dmvk_refute`、`dmvk_ledger`、`dmvk_audit`、`dmvk_lean_probe`、`dmvk_capabilities`、`dmvk_solve`（求根 / 极限 / 积分 / 求和）、`dmvk_derivative`、`dmvk_trace`、`dmvk_replay`、`dmvk_matrix`、`dmvk_numbertheory`、`dmvk_latex`。

客户端配置（Claude Code / Cursor / Cherry Studio 等）：

```json
{
  "mcpServers": {
    "dmvk": {
      "type": "http",
      "url": "https://studio-xuanxixue-dmvk.api-inference.modelscope.net/mcp",
      "headers": {
        "Authorization": "Bearer <你的 ModelScope Access Token>"
      }
    }
  }
}
```

不支持 `type: http` 的旧客户端可改用：

```json
{
  "mcpServers": {
    "dmvk": {
      "command": "npx",
      "args": ["mcp-remote", "https://xuanxixue-dmvk.ms.show/mcp", "--transport", "http-only"]
    }
  }
}
```

握手与调用示例：

```bash
# 1) 握手
curl -s https://studio-xuanxixue-dmvk.api-inference.modelscope.net/mcp \
  -H "Authorization: Bearer $MODELSCOPE_TOKEN" \
  -H "Content-Type: application/json" \
  -d '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18"}}'

# 2) 列出工具
curl -s .../mcp -d '{"jsonrpc":"2.0","id":2,"method":"tools/list"}'

# 3) 调用工具
curl -s .../mcp -d '{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"dmvk_verify","arguments":{"input":"x^2 = x"}}}'
```

---

## 二、七种结论语义

| 状态 | 含义 |
|---|---|
| `PROVEN` | Lean 4 内核已独立检查通过 |
| `EXACT` | 精确运算成立，且两侧定义域一致 |
| `CERTIFIED` | 已获得严格误差界或数值证书 |
| `REFUTED` | 已获得定义域内的严格反例 |
| `CONDITIONAL` | 仅在补充条件下成立 |
| `UNKNOWN` | 当前方法无法判断——**不是证明** |
| `INVALID` | 数学表达式或类型不合法 |

### 诚实性原则

- **找不到反例 ≠ 命题成立** → 报 `UNKNOWN`，绝不报 `EXACT`。
- **代数相等但定义域不同 → `CONDITIONAL`**（如 `(x²-1)/(x-1) = x+1`）。
- **只有 Lean 内核实际检查通过的证明才标 `PROVEN`**；本创空间镜像不含 Lean 与 Mathlib，因此线上判定会如实降级为 `EXACT` / `CONDITIONAL` / `REFUTED` / `UNKNOWN` / `INVALID`，**不会伪造 `PROVEN`**。本地完整版（含 Lean 4.37.1 + Mathlib 4.37.1）可产出 `PROVEN`。

---

## 三、能力边界（不夸大）

- **SOS 非负性证书**：精确平方完成覆盖多变量二次式与部分稀疏高次式，另支持二元齐次四次式有界 Gram 搜索；外部 Gram 证书基大小上限 64，用精确 Schur 补检查半正定性。自动构造不完备——**未命中不表示多项式变号**。
- **自适应反例搜索**：区间分支细化 + 精确候选复核，至多 4 个变量，受预算限制；**没有见证永远只是 `UNKNOWN`**。
- **符号积分**：基本初等规则 + 有理函数子集（多项式除法、重复有理一次因子、平方完成可表示的不可约二次因子、直接识别 `c·P'/P`）。**这不是通用 Risch 算法**，一般指数/对数/三角扩张与高次不可约因子不在覆盖范围。
- **Proof Trace**：哈希链与结构完整性检查始终可用；数学重放目前覆盖四步无约束多项式关系与一阶多项式求导轨迹，其余类型会明确报告"不在重放范围"。

---

## 四、技术实现

```
基础层  bigint / rational / sha256     任意精度整数、精确有理数、SHA-256
表示层  ast / parser / json            Math IR、严格类型系统、JSON
语义层  poly / normalize / domain      多元多项式、超越函数规范化、定义域提取
数值层  interval / refute              严格区间算术、自适应反例搜索
判定层  kernel                         唯一有权产出 Verdict 的模块
证据层  cert / ledger                  证书与只追加审计链
轨迹层  prooftrace / algebra_trace     可重放的推导轨迹
证书层  sos / risch                    精确 Gram 证书与有理积分证书
外部层  lean                           独立形式化内核复核（本地完整版）
接口层  server / mcp                   HTTP API 与 MCP over HTTP
```

- **零外部依赖**：Rust 标准库实现全部精确算术、哈希与 HTTP 服务，可逐行审计、重复构建。
- **可审计**：每个结论带证书指纹，写入只追加 SHA-256 哈希链。
- **封闭执行**：数学计算在内核进程内完成，调用方只能提交输入字符串。

---

## 五、本地运行

```bash
cargo build --release
./target/release/dmvk serve --port 8377
# 打开 http://127.0.0.1:8377
```

带 Lean 与 Mathlib 的完整版：

```bash
export DMVK_LEAN=/path/to/lean/bin/lean
export DMVK_MATHLIB=/path/to/mathlib4
./target/release/dmvk serve --port 8377
```

MCP（stdio）：

```bash
./target/release/dmvk mcp
```

---

## 六、许可

Apache License 2.0。源码：<https://github.com/xuanxixue/dmvk>
