#!/bin/sh
set -e
# DMVK 创空间启动脚本
# 端口：ModelScope 创空间固定 7860，平台会以 PORT 注入；本地可覆盖。
export PORT="${PORT:-7860}"
export DMVK_BIND="${DMVK_BIND:-0.0.0.0}"
export DMVK_UI="${DMVK_UI:-/app/ui/index.html}"
export DMVK_LEDGER="${DMVK_LEDGER:-/data/dmvk-ledger.jsonl}"

# 可选：如果镜像里带 Lean（DMVK_LEAN 指向可执行文件且存在），才启用形式化复核；
# 否则内核自动降级为纯精确运算（不会伪造 PROVEN）。
if [ -n "$DMVK_LEAN" ]; then
  if [ ! -x "$DMVK_LEAN" ]; then
    echo "[dmvk] Lean 不存在（$DMVK_LEAN），降级为纯精确运算模式" >&2
    unset DMVK_LEAN
  fi
fi

exec /app/dmvk serve --port "$PORT"
