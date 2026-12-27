# Pleb

<img width="600" height="400" alt="Pleb" src="https://github.com/user-attachments/assets/51e7cbc5-a953-447b-ba58-d544d131623e" />

**It works like Rust, feels like Go, and abides by the law.**

Pleb is a **100% zero-Rust, self-hosted** compiled systems language with:

- **Ownership & borrowing without GC (S1)** — no data races, no use-after-free, no double-free, and zero `unsafe` blocks. Compiler soundness is proved in **Lean `4.34.0`** (**77/77 theorems** strictly within `[propext, Classical.choice, Quot.sound]`, including `packed_list_no_ref`) and dual-checked in **Bend** (`7/7`).
- **Test-like laws & proofs replayed in Lean (S2)** — write concise `law name(x: int) { ... }` specifications (optional `proof { auto }` synthesizes explicit `case`/`cases`/`done` certificates), unified with `func test_*()` under `pleb test`, and independently replayed by `KernelCheck.lean` (**387 verified laws** across 81 modules, `3/3` broken-kernel mutations caught).
- **Decidable checking (S3)** — no recursion, no macros, no hidden control flow, and **55/55** statically audited worklist budgets so `pleb check` always terminates.
- **Total error channel (S4)** — fallible functions return `(value, err)` with mandatory checking; no exceptions, no panics, no silent integer overflow (`<= 1%` overhead on tight numeric workloads).
- **Canonical formatting (S7)** — one deterministic style (`pleb fmt`), zero bike-shedding.
- **Fast native `-O2`, packed `list<byte>`, `O(1)` tombstone `map::delete` & `< 26 ms` incremental builds** — direct ELF/PE32+/Mach-O64 emission with zero LLVM, linker, or libc dependency, plus a SHA-256 content-addressed base-snapshot cache (**`25.76 ms` median** multi-module rebuild, byte-identical to `--no-cache`).

## Quick Start

### Install (Linux & macOS)

```sh
curl -fsSL https://raw.githubusercontent.com/pleblang/pleb/main/install.sh | sh
```

Windows binaries (`pleb-windows-x86_64.zip`) and source tarballs (`pleb-src.tar.gz`) are published on [GitHub Releases](https://github.com/pleblang/pleb/releases) with `SHA256SUMS`.

### Hello, Pleb

```pleb
import std/io

func main() err {
    return io::print("Hello, world.")
}
```

```sh
pleb run hello.pleb
pleb build -O2 hello.pleb -o hello
pleb check --lint hello.pleb
pleb fmt hello.pleb
```

## Batteries-Included Standard Library & Tooling

- **56 bundled `std/*` modules (317 Lean-replayed laws, 473 runtime checks):** `bytes`, `str`, `unicode`, `utf8`, `strconv`, `path`, `os`, `io`, `bufio`, `fmt`, `log`, `time`, `math`, `math/bits`, `math/rand`, `sort`, `slices`, `maps`, `heap`, `flag`, `net` (incl. native Linux `epoll` multiplexer `net::Poller`), `net/url`, `net/http`, `crypto/{sha256,sha512,hmac,rand,aes,chacha20,ed25519,tls}`, `encoding/{hex,base64,csv,toml,binary,json}`, `compress/{flate,zlib,gzip}`, `archive/{tar,zip}`, linear-time Thompson NFA `regexp`, `html`, `template`, `sync`, `testing`, `image`, `image/png`, and Linux X11 + headless `window`.
- **Go-style MVS package manager:** `pleb.toml` v2, `pleb.sum` (`h1:` SHA-256 tree hash + `laws:` attestation), deterministic Minimal Version Selection (`12/12` Lean-replayed MVS laws), `pleb init`, `pleb get`, `pleb mod {tidy,verify,vendor,graph,why}`, `[replace]`, offline `vendor/`, and a reference pure-Pleb proxy (`tools/pleb-proxy/`).
- **Odin-style docs & LLM brief:** `pleb doc --format json --std` + `docs-site/generate.py` generate `/docs/`, 3-column `/pkg/` with Verified Law Badges, `/llms.txt`, `/llm/lang-brief.md` (`<= 1,500` tokens), `/llm/std-index.md` (`<= 800` tokens), and `/llm/errors.json` — every code fence compiled in CI.

## Flagship Examples (`linux-x86_64`)

- **[`examples/web-server/`](examples/web-server/main.pleb):** Zero-dependency concurrent Linux `epoll`-driven HTTP/1.1 + JSON + SSE + gzip + persistent store server with 12 Lean-replayed router/rate-limiter laws — **26,313 req/s** across 100,000 concurrent keep-alive requests (`0` errors, flat `21.9 → 21.9 MiB` RSS), **256 simultaneous keep-alive connections on a single `epoll` loop** (`2,560` reqs, `0` errors, `7.6 → 7.8 MiB` RSS), and 10,000 `checked_storage = 1` requests (`20,094 req/s`, `0` faults).
- **[`examples/2d-game/`](examples/2d-game/main.pleb):** Real-time 2D arena game over native X11 (`std/window`) or `--headless` RGBA framebuffer (`std/image`, `std/image/png`) with 15 Lean-replayed AABB/grid laws — **558 FPS** (`1.630 ms` median, `4.815 ms` p99 `< 8 ms`), passing both Xvfb X11 and 10,000-frame `checked_storage = 1` runs (`434 FPS`, `5.877 ms` p99).

## Platform Support Tiers

| Tier | Targets | Status |
|---|---|---|
| **Tier 1 (Full Native)** | `linux-x86_64` | Full reproducible `Stage 2 == Stage 3` self-hosting, full native syscalls (`net`, Linux `epoll`, `http`, TLS 1.3, X11 `window`), `-O2`, packed `list<byte>`, `O(1)` tombstone `map::delete`, `25.8 ms` cache, full 15-gate CI & flagship stress suites |
| **Tier 2 (Cross-Compiled / Core)** | `linux-aarch64`, `windows-x86_64`, `macos-aarch64`, `macos-x86_64` | Per-function native ELF64 / PE32+ / Mach-O64 codegen (`verify-binary-format.py` green; native Windows 11 `Stage 2 == Stage 3` verified); OS-specific socket/`epoll`/X11 hooks return S4 `err` stubs on Windows/macOS until `v1.1` |

## Documentation & Benchmarks

| Resource | Contents |
|---|---|
| [Online Docs & `/llms.txt`](https://pleblang.github.io/pleb/) | Odin-style `/docs/` hub, 3-column `/pkg/` portal with Verified Law Badges, and LLM briefs |
| [guide/GUIDE.md](guide/GUIDE.md) | Complete language guide: types, ownership, errors, laws, concurrency, package manager |
| [guide/LAWS.md](guide/LAWS.md) | Comprehensive guide to writing & reading `law` / `proof` blocks (Human + LLM workflow + Lean replay) |
| [guide/ERRORS.md](guide/ERRORS.md) | All 41 compiler error codes (`E001–E306`) and 5 lint warnings (`W101–W105`) |
| [guide/FMT.md](guide/FMT.md) | Canonical formatting rules (`pleb fmt`) |
| [GRAMMAR.md](GRAMMAR.md) | Full EBNF grammar and operator precedence |
| [SPEC.md](SPEC.md) | Formal soundness and decidability guarantees (`S1–S7`) |
| [docs/V1.md](docs/V1.md) | Full `v1.0` launch verification report (bootstrap SHA-256, 15 CI gates, benchmarks, ablation, flagship apps) |
| [docs/BENCHMARKS.md](docs/BENCHMARKS.md) | Measured `linux-x86_64` benchmarks (vs. C, Rust, Go), flagship app stress numbers, and 5-layer safety-vs.-speed ablation |
| [hardening/AUDIT.md](hardening/AUDIT.md) | Trust perimeter, Lean/Bend proofs, citation lock, ownership oracle, and fuzzing audit |

## Roadmap (`v1.1`, Non-Breaking Upgrades)

All `v1.1` performance and platform improvements preserve `v1.0` source compatibility:

- **Packed unboxed numeric slices (`list<int>` / `list<float>`):** Extend `v1.0`'s contiguous unboxed `list<byte>` backing storage to numeric slices and tighter JSON parsing.
- **Native `kqueue` / IOCP event loops & Tier 2 → Tier 1 OS backends:** Full native Win32/Winsock2/IOCP and Darwin BSD/`kqueue`/Cocoa hooks for `std/net` and `std/window` on Windows and macOS (Linux `epoll` ships in `v1.0`).

## License

MIT — see [LICENSE](LICENSE).
