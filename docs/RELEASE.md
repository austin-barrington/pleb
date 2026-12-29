# Pleb `v0.9.0` Verification Record

Release: `v0.9.0` (Tier 1 targets: `linux-x86_64`, `windows-x86_64`). `linux-aarch64`, `macos-aarch64`, and `macos-x86_64` cross-emitters are checked structurally and planned for Tier 1 support in `v1.0`.

## Summary

- Language and runtime: move-by-default ownership with scoped `&` and `&mut` borrows over copy-on-write storage, packed `list<byte>` backing storage, `O(1)` tombstone `map::delete`, recoverable `(value, err)` error checking (no exceptions; out-of-bounds list and slice accesses abort), acyclic call graphs, loop-free `law` declarations with synthesized certificates replayed in Lean `4.34.0`, and `pleb fmt`.
- Platforms: direct native ELF64 and PE32+ emission without LLVM, a C compiler, or an external linker (direct syscalls on Linux; system DLL imports including `WS2_32.dll` on Windows). Windows supports `std/os`, Winsock2 `std/net` (TCP, UDP, `WSAPoll`, `select` connect timeout, non-blocking `_nb`), `std/net/http`, `std/crypto/tls`, and `std/task`; Linux-only `epoll`, Unix-domain sockets, and X11 `window` return unsupported errors on Windows until `v1.0`.
- Standard library and tooling: 59 bundled `std/*` modules with 326 Lean-replayed laws, MVS package manager (`pleb.toml` v2, `pleb.sum` `h1:` and `laws:` entries, offline `vendor/`), `pleb lsp`, `--format json` on `pleb check`/`test`/`doc`, and generated `/llms.txt` reference files.
- Build cache: `pleb-bcache-v5` (`PLBC\x03`) stores module and runtime blocks with symbolic prefixes (`selfmod.`, `depmod:`, `stdmod:`, `selfrt.`) and sorted map keys so unrelated programs sharing transitive stdlib imports (such as `std/crypto/ed25519`) reuse cached blocks cleanly and match `--no-cache` byte-for-byte.

## Verification Gates (`v0.9.0`)

| Gate | Result |
| --- | --- |
| Embed, citations, S3 budgets | `embed.py --check` OK; `103/103` citations match `hardening/citations.lock.json`; `55/55` bounded loops verified across 8 compiler files |
| Self-host bootstrap (`Stage 1 -> Stage 2 == Stage 3`) | Clean-room `/usr/bin/env -i` self-host bootstrap, `-O2` byte-identical `Stage 2 == Stage 3`, verified in CI for `pleb v0.9.0` |
| Native Windows (`windows-x86_64`) | `scripts/check-windows-native.ps1` passed: `--version`, `check --std`, `std/os` (39 checks), Winsock2 `std/net` + HTTP/1.1 loopback (42 checks), TLS 1.3 loopback (`TLS_CHACHA20_POLY1305_SHA256`), `std/task` (20 checks), `pleb test` + `--format json`, and Windows shared-cache `-O2` `ed25519` parity |
| Stdlib (`linux-x86_64`) | `pleb check --std` OK; `check-stdlib.py` passed: `tier1` (107), `tier2-crypto-enc` (522), `tier2-net-http` (235), `tls13` (6 OpenSSL clients), `tier3` (46, headless), `heap`, `net limits`, `std-task` (1,942 checks + `E033` borrow reject) |
| Package manager, JSON CLI, LSP, docs | `check-pkg-manager.py` OK; `check-json-cli.py` OK; `check-lsp.py` OK; `check-docs.py` OK (`59` `/pkg/` pages, `326` stdlib laws, `49` catalog rows, `lang-brief.md` 1,165 / 944 <= 1,500 tokens, `std-index.md` 689 / 579 <= 800 tokens, `24` compiled doc fences, 0 broken links across 68 HTML pages) |
| Conformance, errors, formatting, cross-module, native | `check-conformance.py` OK (`100` formatter, `500` type, `37` ownership, `31` control-flow, `50` negative proofs, `310` native corpus units); `check-errors-matrix.py` OK (`41/41` codes, `5/5` lint warnings `W101–W105`); `check-fmt.py` OK (`100` canonical, `22` legacy baseline); `check-cross-module.py` OK (`10/10`); `compiler/check-native.sh` OK |
| Optimizer parity & build cache | `check-opt-parity.py` OK: `13/13` workloads `-O0 == -O1 == -O2`; cross-program `-O2` shared-cache `std/crypto/ed25519` byte-identical to `--no-cache` across 3 distinct programs; incremental rebuild median `40.20 ms` (`< 50 ms` budget) |
| Cross-target binary formats | `verify-binary-format.py` OK across all 4 non-host targets (`linux-aarch64` ELF64, `windows-x86_64` PE32+ with 4 DLLs / 61 imports, `macos-aarch64` and `macos-x86_64` Mach-O64 with ad-hoc SHA-256 code signatures) |
| Flagship examples (`linux-x86_64`) | `check-examples.py` OK: `web-server` `-O2` (100k concurrent reqs, 0 errors, 256-conn `epoll`, restart persistence) and `checked_storage = 1` (10k reqs, 0 errors); `2d-game` `-O2` (10k frames, `p99 < 8.0 ms`, PNG+JSON OK) and `checked_storage = 1` (`p99 < 16.0 ms` debug-invariant budget) |
| Lean `4.34.0` proofs & certificate replay | `NativeStorage.lean` passed (`24/24` theorems within `[propext, Classical.choice, Quot.sound]`, 2 zero-axiom); `emit-certificates.py` + `replay-certificates.sh` replayed `396/396` laws across `84` certificates (`0` rejected, `50` invalid proofs rejected) |
| Installers | `install.sh` (`sh -n`) and `install.ps1` (PowerShell parser) verified against mock `v0.9.0` archives, `SHA256SUMS`, extraction, and `--version` |

See [BENCHMARKS.md](BENCHMARKS.md) for benchmark methodology and [../hardening/AUDIT.md](../hardening/AUDIT.md) for the formal trust boundary.
