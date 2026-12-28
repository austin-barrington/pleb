# Pleb

<img width="600" height="400" alt="Pleb" src="https://github.com/user-attachments/assets/51e7cbc5-a953-447b-ba58-d544d131623e" />

**Safe by ownership, simple by design, and proved by law.**

[Interactive Playground](https://play.pleblang.org) · [Documentation & `/pkg/`](https://pleblang.org) · [5-Minute Quickstart](https://pleblang.org/docs/quickstart/) · [Benchmarks](docs/BENCHMARKS.md) · [`/llms.txt`](https://pleblang.org/llms.txt)

Pleb is a self-hosted compiled systems language built around a simple workflow: **write clean value-oriented code, state critical invariants as 3-line `law`s, and let Lean `4.34.0` verify the compiler's word.**

- **Ownership & borrowing without GC or lifetime annotations** — move by default, scoped `&` / `&mut` borrows, zero data races, and zero `unsafe` blocks.
- **Test-like `law`s replayed in Lean `4.34.0`** — write universal properties right beside `func test_*()`, run both with `pleb test`, and replay exported proof certificates in an independent theorem prover.
- **One total `err` channel** — fallible functions return `(value, err)` with mandatory handling; no exceptions, no panics, no unguarded division by zero, and no silent integer overflow.
- **Decidable & canonical** — acyclic call graphs (no recursion or macros), bounded compile-time checking that always terminates, and one zero-config format (`pleb fmt`).
- **Zero-dependency native binaries** — direct ELF64, PE32+, and Mach-O64 emission with no LLVM, no libc, and no system linker (`< 28 ms` incremental builds, `1.34 MB` `FROM scratch` containers).

## Quick Start

### Install

**Linux & macOS:**
```sh
curl -fsSL https://pleblang.org/install.sh | sh
```

**Windows (PowerShell):**
```powershell
irm https://pleblang.org/install.ps1 | iex
```

Or try Pleb instantly in your browser at **[play.pleblang.org](https://play.pleblang.org)**. Both installers resolve the latest published release, verify `SHA256SUMS`, and check `pleb --version`. Prebuilt archives for all five targets are on [GitHub Releases](https://github.com/pleblang/pleb/releases).

### Write a function, state a law, prove it

Save as `clamp.pleb`:

```pleb
import std/io

func clamp_nonneg(x: int) int {
    if x < 0 { return 0 }
    return x
}

law clamp_nonneg_ge_zero(x: int) {
    clamp_nonneg(x) >= 0
}

func test_clamp() err {
    if clamp_nonneg(-5) != 0 { return error("expected 0") }
    return noerr
}

func main() err {
    return io::print("ok " + clamp_nonneg(-5).to_str())
}
```

```sh
pleb test clamp.pleb
# PROVED  clamp_nonneg_ge_zero
# PASS    test_clamp
# 1 laws proved, 1 passed, 0 failed

pleb run clamp.pleb
# ok 0

pleb build -O2 clamp.pleb -o clamp
pleb check --lint clamp.pleb
pleb fmt clamp.pleb
```

## Trust Boundary & Verification

Being explicit about what is formally proved vs. tested:

- **Formally proved in Lean `4.34.0` (and dual-checked in Bend):** The `S1` ownership/borrow checker and `NativeStorage` seam (**77/77** theorems strictly within `[propext, Classical.choice, Quot.sound]`, **7/7** Bend checks), plus independent replay of accepted `S2` loop-free `law` certificates (**387/387** laws across 81 modules, **3/3** injected broken-kernel mutations caught).
- **Tested rather than proved down to machine bytes:** Parsing, typechecking, IR lowering, optimization, and native binary emission are audited via `checked_storage = 1` invariant builds, a **1,200-case** Lean differential ownership oracle, conformance/error matrices, fuzzing, and reproducible `Stage 2 == Stage 3` self-hosting.
- **Bootstrap provenance:** Originally bootstrapped from a pinned Stage 0 seed; now builds strictly self-hosted (`Stage 2 == Stage 3` byte-identical) with zero external compiler dependencies in public CI.
- **Full details:** See [hardening/AUDIT.md](hardening/AUDIT.md) for the exact trust perimeter and open items.

## Scope & Trade-offs

Pleb trades maximal expressiveness for decidable verification, fast builds, and small static binaries:

- **No recursion (`E106`)** — call graphs are strictly acyclic to guarantee termination of `S3` checks and straightforward inlining; use `for` loops instead.
- **No user-defined generics** — built-in typed containers cover `list<T>`, `map<K, V>`, `opt<T>`, `channel<T>`, and `handle<T>`.
- **No foreign-function interface (FFI)** — binaries issue direct OS syscalls with zero external C library dependencies.
- **Loop-free laws (`E209`)** — `law` specifications verify pure, loop-free core logic; test stateful or loop-heavy shells with `func test_*()`.
- **Tier 2 OS backends** — `linux-aarch64`, `windows-x86_64`, and `macos-{aarch64,x86_64}` emit verified native binaries for CLI, file, and law workloads, while OS-specific socket/`epoll`/X11 hooks return `err` stubs on Windows and macOS until `v1.1`.

## Batteries-Included Standard Library & Tooling

- **59 bundled `std/*` modules (326 Lean-replayed laws):** `bytes`, `str`, `unicode`, `utf8`, `strconv`, `path`, `os`, `io`, `bufio`, `fmt`, `log`, `time`, `math`, `math/bits`, `math/rand`, `sort`, `slices`, `maps`, `heap`, `flag`, `net` (incl. Linux `epoll` `net::Poller`), `net/url`, `net/http`, `crypto/{sha256,sha512,hmac,rand,aes,chacha20,ed25519,p256,keys,tls}`, `encoding/{hex,base64,csv,toml,binary,json}`, `compress/{flate,zlib,gzip}`, `archive/{tar,zip}`, Thompson NFA `regexp`, `html`, `template`, `sync`, `task` (cooperative M:N tasks), `testing`, `image`, `image/png`, and Linux X11 + headless `window`.
- **MVS package manager:** `pleb.toml` v2, `pleb.sum` (`h1:` SHA-256 tree hash + `laws:` attestation), deterministic Minimal Version Selection (`12` Lean-replayed laws), `pleb init [--ai] [--claude]`, `pleb get`, `pleb mod {tidy,verify,vendor,graph,why}`, offline `vendor/`, and a pure-Pleb module proxy (`tools/pleb-proxy/`).
- **Developer & AI tooling:** `--format json` on `pleb check` and `pleb test`, in-binary `pleb lsp` (diagnostics, hover with verified law badges, go-to-definition, symbols, formatting, quick-fixes), [`tree-sitter-pleb`](https://github.com/pleblang/tree-sitter-pleb), [`pleb-vscode`](https://github.com/pleblang/pleb-vscode), and [`pleb-mcp`](https://github.com/pleblang/pleb-mcp).
- **Integrated docs & LLM brief:** `pleb doc --format json --std` + `docs-site/generate.py` build `/docs/`, `/pkg/`, `/llms.txt`, `/llm/lang-brief.md` (`<= 1,500` tokens), `/llm/std-index.md` (`<= 800` tokens), and `/llm/errors.json` — with every doc code fence compiled in CI.

## Flagship Examples (`linux-x86_64`)

- **[`examples/web-server/`](examples/web-server/main.pleb):** Zero-dependency Linux `epoll` HTTP/1.1 + JSON + SSE + gzip server with 12 Lean-replayed router and rate-limiter laws (**26,313 req/s** across 100k keep-alive requests, flat `21.9 MiB` RSS; `FROM scratch` [`Dockerfile`](examples/web-server/Dockerfile) included):
  ```sh
  docker build -f examples/web-server/Dockerfile -t pleb-web-server .
  docker run --rm -p 8080:8080 pleb-web-server
  ```
- **[`examples/2d-game/`](examples/2d-game/main.pleb):** Real-time 2D arena game over native X11 (`std/window`) or `--headless` RGBA framebuffer (`std/image/png`) with 15 Lean-replayed AABB and grid laws (**558 FPS**, `4.8 ms` p99).

## Platform Support Tiers

| Tier | Targets | Status |
|---|---|---|
| **Tier 1 (Full Native)** | `linux-x86_64` | Full reproducible `Stage 2 == Stage 3` self-hosting, full native syscalls (`net`, Linux `epoll`, `http`, TLS 1.3, X11 `window`), `-O2`, packed `list<byte>`, `< 28 ms` build cache, full CI & stress suites |
| **Tier 2 (Cross-Compiled / Core)** | `linux-aarch64`, `windows-x86_64`, `macos-aarch64`, `macos-x86_64` | Native ELF64 / PE32+ / Mach-O64 codegen (`verify-binary-format.py` green; native Windows 11 `Stage 2 == Stage 3` verified); OS-specific socket/`epoll`/X11 hooks return `err` stubs on Windows/macOS until `v1.1` |

## Documentation & Benchmarks

| Resource | Contents |
|---|---|
| [Interactive Playground](https://play.pleblang.org) | Run, format, check, and prove Pleb `law`s in your browser with shareable links |
| [Online Docs & `/llms.txt`](https://pleblang.org/) | Static `/docs/` hub, 3-column `/pkg/` portal with Verified Law Badges, and LLM briefs |
| [guide/QUICKSTART.md](guide/QUICKSTART.md) | 5-minute Quickstart: install, first law, `pleb test`, error handling, JSON CLI, and editor setup |
| [guide/GUIDE.md](guide/GUIDE.md) | Complete language guide: types, ownership, errors, laws, concurrency, package manager |
| [guide/LAWS.md](guide/LAWS.md) | Writing & reading `law` / `proof` blocks (Human + LLM workflow + Lean `4.34.0` replay) |
| [guide/ERRORS.md](guide/ERRORS.md) | All 41 compiler error codes (`E001–E306`) and 5 lint warnings (`W101–W105`) |
| [guide/FMT.md](guide/FMT.md) | Canonical formatting rules (`pleb fmt`) |
| [GRAMMAR.md](GRAMMAR.md) | Full EBNF grammar and operator precedence |
| [SPEC.md](SPEC.md) | Formal soundness and decidability contract (`S1–S8`) |
| [docs/BENCHMARKS.md](docs/BENCHMARKS.md) | Cross-language benchmarks, hardware specs, flagship stress numbers, and safety-vs.-speed ablation |
| [docs/V1.md](docs/V1.md) | `v1.0` 15-gate release verification record |
| [hardening/AUDIT.md](hardening/AUDIT.md) | Formal trust perimeter, Lean/Bend proofs, citation lock, ownership oracle, and fuzzing audit |

## Ecosystem & Community

| Repository | Purpose |
| --- | --- |
| [`pleblang/pleb-examples`](https://github.com/pleblang/pleb-examples) | 6 progressive runnable example tracks (incl. Lean `4.34.0` replay CI & `1.34 MB` `FROM scratch` HTTP container) |
| [`pleblang/tree-sitter-pleb`](https://github.com/pleblang/tree-sitter-pleb) | Tree-sitter grammar and editor highlight queries |
| [`pleblang/pleb-vscode`](https://github.com/pleblang/pleb-vscode) | Official extension for VS Code, Cursor, and OpenVSX (`.vsix` on Releases) |
| [`pleblang/pleb-mcp`](https://github.com/pleblang/pleb-mcp) | Official Model Context Protocol (MCP) server and Agent Skill |

- Discussions & Q&A: [GitHub Discussions](https://github.com/pleblang/pleb/discussions)
- Contributing: [CONTRIBUTING.md](CONTRIBUTING.md)
- Security & soundness reporting: [SECURITY.md](SECURITY.md)

## Roadmap (`v1.1`, Non-Breaking Upgrades)

All `v1.1` performance and platform improvements preserve `v1.0` source compatibility:

- **Packed unboxed numeric slices (`list<int>` / `list<float>`):** Extend `v1.0`'s contiguous unboxed `list<byte>` backing storage to numeric slices and tighter JSON parsing.
- **Native `kqueue` / IOCP event loops & Tier 2 → Tier 1 OS backends:** Full native Win32/Winsock2/IOCP and Darwin BSD/`kqueue`/Cocoa hooks for `std/net` and `std/window` on Windows and macOS.

## License

MIT — see [LICENSE](LICENSE).
