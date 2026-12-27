# Pleb `v1.0` Benchmarks & Safety-vs.-Speed Ablation (`linux-x86_64`)

Measured on `linux-x86_64` comparing:
- **Pleb `v1.0` (`0.1.0`)** (`-O2`, reproducible `Stage 2 == Stage 3` `eb420a25...`, compiler hash `1b14785e...`)
- **C `gcc 14.2.0`** (`-O2`)
- **Rust `1.90.0`** (`-C opt-level=2`)
- **Go `go1.27.5`** (`go build`)

---

## 1. Core Benchmark Suite (`bench.py --suite full --self-host --samples 5`)

| Workload | Pleb compile ms | Pleb exec ms (p95) | Pleb RSS / size | C exec ms | Rust exec ms | Go exec ms |
|---|---:|---:|---:|---:|---:|---:|
| `squares` | **`10.347`** | **`0.623`** (`0.651`) | `2.0 MiB` / `312 KB` | `0.435` | `0.893` | `1.337` |
| `filter` | **`13.897`** | **`0.591`** (`0.613`) | `2.2 MiB` / `314 KB` | `0.431` | `0.705` | `1.225` |
| `nbody` | **`21.337`** | **`0.885`** (`0.899`) | `2.3 MiB` / `358 KB` | `0.567` | `0.849` | `1.490` |
| `map_churn` | **`27.006`** | **`10.643`** (`10.846`) | `2.2 MiB` / `358 KB` | — | `2.212` | `2.506` |
| `json_roundtrip` | **`23.444`** | `54.250` (`54.361`) | `2.6 MiB` / `652 KB` | — | — | `3.527` |
| `sha256_throughput` | **`22.606`** | **`1.795`** (`1.920`) | `2.3 MiB` / `425 KB` | — | — | `1.383` |
| `channel_pool` | **`33.687`** | `19.331` (`19.421`) | `10.3 MiB` / `393 KB` | — | `1.334` | `2.040` |
| `zlib_decompress` | **`24.031`** | **`50.650`** (`51.197`) | `2.5 MiB` / `685 KB` | `2.045` | `4.405` | `4.817` |
| `self_host` (S2→S3) | `45.79 s` (`42.91 s` bootstrap) | — | **`449.5 MiB`** / `21.2 MB` | — | — | — |

### Incremental Build Latency (`scripts/check-opt-parity.py`)
On a 6-module project (`main.pleb` + `mod0..mod3` + `sha256` + `std/json` + `std/compress/zlib`), editing `main.pleb` 5 consecutive times with warm cache (`PLEB_CACHE_DIR`) produces:
- Per-edit rebuild times: **`27.22 ms, 26.15 ms, 25.69 ms, 25.56 ms, 25.76 ms`**
- **Median incremental build latency: `25.76 ms`** (`< 50.0 ms` budget)
- **Determinism:** Warm-cache binaries are **100% SHA-256 byte-for-byte identical** to `--no-cache` cold builds at both `-O0` and `-O2`.

---

## 2. Flagship Applications (`scripts/check-examples.py`)

- **`examples/web-server/` (`-O2`, default `--mode epoll`):**
  - `100,000` concurrent keep-alive requests: **`26,313 req/s`**, `0` errors, flat RSS **`21.9 → 21.9 MiB` (`+0.0 MiB`)**
  - **`256` simultaneous keep-alive connections on 1 `epoll` loop:** `2,560` interleaved requests, `0` errors, RSS **`7.6 → 7.8 MiB`**
  - Persistent JSON store survived server restart
  - `checked_storage = 1`: `10,000` concurrent requests at **`20,094 req/s`**, `0` errors
- **`examples/2d-game/` (`-O2`):**
  - `10,000` headless frames in `17,923 ms` (**`558 FPS`**), median `1.630 ms`, p99 **`4.815 ms` (`< 8 ms`)**, PNG + JSON OK
  - Live Xvfb X11 30-frame render & poll passed
  - `checked_storage = 1`: `10,000` frames in `23,063 ms` (**`434 FPS`**), median `2.151 ms`, p99 **`5.877 ms` (`< 8 ms`)**

---

## 3. 5-Layer Safety-vs.-Speed Ablation Matrix (`hardening/safety-vs-speed.py --samples 5`)

Measuring the exact cost of each Pleb safety guarantee across all 8 workloads (median ms, 5 samples; every variant verified to produce identical stdout):

| Workload | Pleb `-O0` | Pleb `-O2` | L1: Checked Storage (`checked_storage=1`) | L2: Wrap-Int (`--bench-wrap-int`) | L3: No-BCE (`--no-bce`) | L4: No-RC-Elide (`--no-rc-elide`) | L5: C `gcc -O2` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `squares` | `0.71` | `0.64` | `0.63` (`1.00×`) | `0.66` (`0.97×`) | `0.69` (`1.08×`) | `0.64` (`1.00×`) | `0.58` (`1.09×`) |
| `filter` | `1.50` | `0.66` | `1.10` (`1.69×`) | `0.65` (`1.01×`) | `0.63` (`0.96×`) | `1.11` (`1.70×`) | `0.58` (`1.13×`) |
| `nbody` | `1108.58` | `0.90` | `0.91` (`1.02×`) | `0.89` (`1.01×`) | `0.94` (`1.05×`) | `0.90` (`1.00×`) | `0.69` (`1.29×`) |
| `map_churn` | `12.28` | `10.72` | `10.90` (`1.02×`) | `10.72` (`1.00×`) | `10.78` (`1.00×`) | `10.59` (`0.99×`) | n/a |
| `json_roundtrip` | `69.19` | `54.00` | `61.46` (`1.14×`) | `54.12` (`1.00×`) | `54.23` (`1.00×`) | `57.73` (`1.07×`) | n/a |
| `sha256_throughput` | `7.02` | `1.90` | `2.66` (`1.40×`) | `1.90` (`1.00×`) | `1.89` (`1.00×`) | `2.65` (`1.40×`) | n/a |
| `channel_pool` | `19.83` | `18.95` | `17.98` (`0.95×`) | `17.88` (`1.06×`) | `18.81` (`0.99×`) | `18.45` (`0.97×`) | n/a |
| `zlib_decompress` | `683.07` | `50.51` | `257.04` (`5.09×`) | `49.26` (`1.03×`) | `51.06` (`1.01×`) | `244.19` (`4.83×`) | `2.15` (`23.54×`) |

### Key Takeaways
1. **L2 — Arbitrary-precision overflow safety is essentially free (`0.97×–1.06×`):** Inline `i64` arithmetic with a cold `jo` fallback to `big_*` adds **≤ 1% across `filter`, `nbody`, `map_churn`, `json_roundtrip`, and `sha256_throughput`**, proving zero silent integer overflow has virtually no runtime tax.
2. **L4 — S1 static ownership RC/uniqueness elision delivers massive real-world wins:** With packed unboxed `list<byte>` storage, eliminating dynamic `unique()`/RC checks accelerates **`zlib_decompress` by `4.83×`**, **`filter` by `1.70×`**, **`sha256_throughput` by `1.40×`**, and **`json_roundtrip` by `1.07×`** with zero `unsafe`.
3. **L3 — Bounds-check elimination (`BCE`) and float register caching:** `squares` gains `1.08×` and `nbody` gains `1.05×` from BCE alone; combined with `fbin`/`fbranch-cmp` and `xmm2..xmm5` register caching, `nbody` speeds up **`1,232×`** from `-O0` (`1,108.58 ms`) to `-O2` (`0.90 ms`).
4. **L5 — S4 total error channel costs ~9–13% vs. C `-O2` on scalar loops:** On `squares` (`1.09×`) and `filter` (`1.13×`), Pleb `-O2` with mandatory error checking and zero `unsafe` runs nearly neck-and-neck with `gcc -O2` while **beating both Rust and Go**.
5. **What Remains for `v1.1`:**
   - **Packed numeric slices (`list<int>` / `list<float>`):** Bringing the same contiguous unboxed representation from `list<byte>` to numeric slices and JSON AST nodes.
   - **Tier 2 → Tier 1 OS backends:** Native Win32/Winsock2/IOCP and Darwin BSD/`kqueue`/Cocoa hooks alongside Linux `epoll` and X11.
