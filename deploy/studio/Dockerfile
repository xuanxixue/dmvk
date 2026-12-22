# DMVK 创空间镜像 —— 零外部依赖的确定性数学验证内核
# Rust 服务（HTTP + MCP over HTTP）直接监听 0.0.0.0:7860（ModelScope 创空间唯一对外端口）。
# rust:1.83-bookworm 是已验证可用的基础镜像；
# 源码已避免使用 Rust 1.86+ 的 f64::next_up/next_down 与 1.89+ 的 File::lock，
# 因此该版本编译器即可完整构建。
FROM rust:1.83-bookworm AS build
WORKDIR /src
COPY Cargo.toml Cargo.lock ./
COPY src ./src
RUN cargo build --release

FROM debian:bookworm-slim
RUN apt-get update && apt-get install -y --no-install-recommends curl ca-certificates \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /app
COPY --from=build /src/target/release/dmvk /app/dmvk
COPY ui /app/ui
COPY entrypoint.sh /app/entrypoint.sh
RUN chmod +x /app/dmvk /app/entrypoint.sh && mkdir -p /data
ENV DMVK_BIND=0.0.0.0 \
    PORT=7860 \
    DMVK_UI=/app/ui/index.html \
    DMVK_LEDGER=/data/dmvk-ledger.jsonl
EXPOSE 7860
ENTRYPOINT ["/app/entrypoint.sh"]
