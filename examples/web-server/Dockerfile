# Multi-stage static binary build for examples/web-server (Linux x86-64 / AArch64).
# Build from the repository root:
#   docker build -f examples/web-server/Dockerfile -t pleb-web-server .
# Run:
#   docker run --rm -p 8080:8080 pleb-web-server

FROM debian:bookworm-slim AS builder

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl tar \
    && rm -rf /var/lib/apt/lists/*

ENV PLEB_INSTALL_DIR=/usr/local/bin
COPY install.sh /tmp/install.sh
RUN sh /tmp/install.sh

WORKDIR /src
COPY examples/web-server ./examples/web-server
RUN mkdir -p /out && pleb build -O2 examples/web-server/main.pleb -o /out/web-server

FROM scratch
COPY --from=builder /out/web-server /web-server
EXPOSE 8080
ENTRYPOINT ["/web-server", "--port", "8080", "--mode", "epoll"]
