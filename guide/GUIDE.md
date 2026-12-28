# Pleb

Safe by ownership, simple by design, and proved by law.

Pleb is a self-hosted, general-purpose compiled programming language. It gives you:

- **Ownership and borrowing** backed by copy-on-write value semantics and Lean-verified storage invariants (with `-O2` ownership-driven RC and `unique()` elision).
- **A single total error channel (S4):** every fallible function returns `(value, err)` or `err`. No exceptions, no panics on OS/parse errors, no hidden control flow.
- **Machine-checked laws and proofs:** declare invariants directly in `.pleb` source, checked by Pleb's decidable kernel and replayable in **Lean `4.34.0`**.
- **One canonical format (S7):** `pleb fmt` is deterministic, total, and confluent.
- **Zero-dependency standard library & toolchain:** 59 bundled `std/*` modules with **320+ Lean-replayed laws**, native x86-64/AArch64 binaries, `< 50 ms` incremental builds, and built-in `pleb get` / `pleb mod` package management.

```pleb
import std/io

func main() err {
    name, problem := io::input()
    if problem != noerr {
        return error("input failed: %s", problem.to_str())
    }
    return io::print("hello, " + name)
}
```

## The philosophy

1. **The compiler is your enemy, and your best friend.** It rejects aliasing bugs, unchecked errors, division by possibly zero divisors, and unproved laws — and emits an exact code (`E001`–`E306`, `W101`–`W105`), span, and actionable fix.
2. **Errors are values.** Every fallible function returns `err` as its final return value. The caller must compare `e` against `noerr` or return it in the same block (`E005`).
3. **Code proves what it claims.** Loop-free core logic can declare `law` / `proof` blocks checked structurally by the compiler and replayable in Lean `4.34.0` using only `[propext, Classical.choice, Quot.sound]`.
4. **One way to write code.** `pleb fmt` is deterministic and confluent. Style arguments end at the formatter.
5. **Batteries-included, law-verified standard library.** `std/*` ships 59 bundled modules (I/O, OS, networking, HTTP/1.1, TLS 1.3, modern cryptography, cooperative tasks, compression, archives, linear-time regex, PNG, and native windowing) with zero external toolchain dependencies.

## Hello, world

```pleb
import std/io

func main() err {
    return io::print("hello, world")
}
```

Compile and run:

```
$ pleb build main.pleb -o hello
$ ./hello
hello, world
```

## Types

Pleb is statically typed. Every value has a concrete type known at compile time.

### Primitives

| Type     | Description                                       | Example               |
|----------|---------------------------------------------------|-----------------------|
| `int`    | arbitrary-precision signed integer (inline i64 fast path + exact bignum promotion on overflow) | `42`, `-1`, `0xff`    |
| `float`  | IEEE 754 double-precision floating point          | `3.14`, `1e10`        |
| `bool`   | boolean truth value                               | `true`, `false`       |
| `byte`   | unsigned 8-bit integer                            | `0x00`, `0xff`        |
| `str`    | immutable UTF-8 text (escapes `\"` and `\\` only) | `"hi"`, `"a\\b"`      |
| `err`    | total error channel value                         | `noerr`, `error("x")` |

### Compound types

Tuples, `struct` products, and `choice` sum types are first-class and exportable across modules:

```pleb
type Point = (int, int)

struct User {
    name: str,
    age:  int,
}

choice Shape {
    circle(int),
    rect(int, int),
}

func area(s: Shape) int {
    return case s {
        circle(r)  => r * r * 314 / 100,
        rect(w, h) => w * h,
    }
}
```

### Built-in containers

Pleb has no user generics. The type system provides built-in concrete containers:

```pleb
func container_demo() int {
    xs: list<int> = [1, 2, 3]
    m := map<str, int>{"a": 1, "b": 2}
    found := m.get("a")
    val := if found.is_some { found.value } else { 0 }
    return xs.len() + val
}
```

- `list<T>` — dynamically grown value-semantic array (`push`, `pop`, `len`, `get`, `slice`, `clone`).
- `map<K, V>` — $O(1)$ open-addressed hash table (`put`, `get`, `delete`, `keys`, `len`).
- `opt<T>` — optional value (`opt.none`, `opt.some(v)`, `.is_some`, `.value`).
- `channel<T>` / `handle<T>` — typed message-passing channels and thread/task join handles (`std/sync`, `std/task`).

## Ownership and borrowing

Every variable owns its value uniquely at the source level, backed by copy-on-write reference-counted storage with compile-time borrow checking (proved sound in Lean `S1Composition.lean`) and `-O2` ownership-driven RC/`unique()` elision when values are provably unaliased.

### Move by default and explicit `.clone()`

```pleb
import std/io

func move_demo() err {
    x := "hello"
    y := x.clone()
    z := x
    # x is now moved (using x here raises E038)
    return io::print(y + " " + z)
}
```

### Borrowing (`&T` and `&mut T`)

1. At any point, a value has either a unique owner, **one** `&mut` borrow, or **any number** of `&` borrows.
2. References cannot be stored in structs (`E033`) or returned from functions (`E034`), so no lifetime annotations exist.
3. Temporary expressions cannot be borrowed (`E035`) — bind to a local name first.

```pleb
struct Counter {
    count: int,
}

func peek(c: &Counter) int {
    return c.count.clone()
}

func bump(c: &mut Counter) {
    c.count = c.count + 1
}

func borrow_demo() int {
    c := Counter{count: 0}
    bump(&mut c)
    return peek(&c)
}
```

## Total error handling (S4)

Every fallible function declares `err` as its final return element. The compiler rejects any path that drops an `err` without comparing it to `noerr` or returning it (`E005`).

```pleb
func safe_div(a: int, b: int) (int, err) {
    if b == 0 {
        return 0, error("division by zero")
    }
    return a / b, noerr
}

func run_div(x: int) (int, err) {
    q, problem := safe_div(x, 2)
    if problem != noerr { return 0, problem }
    return q + 1, noerr
}
```

Division and remainder (`/`, `%`) on `int` and `byte` statically require a nonzero literal or a zero-checked bare local variable (`E014`).

## Control flow and loops

Pleb has `for` loops (`for init; cond; step`, `for cond`, `for`, `for x in xs`, `for k, v in m`), `if` / `else if` / `else` (usable as an expression when `else` is present), `break`, and `continue`.

```pleb
func sum_squares(n: int) int {
    total := 0
    for i := 0; i < n; i = i + 1 {
        total = total + i.clone() * i
    }
    return total
}
```

Recursion is forbidden (`E106`): the function call graph is strictly acyclic, guaranteeing decidable termination analysis (S3) and trivial acyclic inlining in `-O1`/`-O2`.

## Functions and non-capturing lambdas

Functions are first-class values (`func(int) int`), and anonymous functions cannot capture outer variables (preventing closure aliasing bugs):

```pleb
func apply(f: func(int) int, x: int) int {
    return f(x)
}

func demo_apply() int {
    return apply(func(n: int) int { return n * 2 }, 21)
}
```

## Laws and proofs

Loop-free functions can be paired with `law` declarations that look like parameterized compile-time tests. When `proof { ... }` is omitted (or written `proof { auto }`), Pleb's bounded S3 synthesizer expands `if`/`case` guards into explicit elementary proof steps checked by Pleb's kernel and independently replayed in **Lean `4.34.0`**:

```pleb
func max_int(a: int, b: int) int {
    return if a >= b { a } else { b }
}

law max_int_commutes(a: int, b: int) {
    max_int(a, b) == max_int(b, a)
}
```

You can still write `{ for a: int, b: int: ... }` and explicit `proof { ... }` blocks whenever you want structural `induct` or lemma reuse:

- Use `auto` (or omit `proof`) for direct reduction, `if`-guard splits, and `bool`/`choice` case splits — Lean `4.34.0` replays the exact synthesized certificate with zero expansion of the trusted kernel.
- Use `case <pred> { ... }` for boolean/inequality splits and `cases <val> { case <ctor> { ... } }` or `induct <val> { ... }` for structural splits over `bool`, `int`, `list<T>`, `opt<T>`, and `choice`.
- Functions containing `for` loops cannot be lawed (`E209`); factor pure core invariants into loop-free helper functions and prove laws over those helpers.
- Run `pleb test` to see both `PROVED` laws and `PASS`/`FAIL` runtime `test_*` functions in one unified summary. See [LAWS.md](LAWS.md) for the full guide.

## Concurrency

Threads communicate exclusively by moving values over typed `sync::channel<T>(cap)` buffers, spawned via non-capturing `sync::spawn(fn, args...)`:

```pleb
import std/io
import std/sync

func producer(ch: channel<int>) err {
    for i := 0; i < 4; i = i + 1 {
        serr := ch.send(i.clone())
        if serr != noerr { return serr }
    }
    return ch.close()
}

func main() err {
    ch := sync::channel<int>(4)
    h  := sync::spawn(producer, ch.clone())
    total := 0
    for i := 0; i < 4; i = i + 1 {
        v, rerr := ch.recv()
        if rerr != noerr { return rerr }
        total = total + v
    }
    jerr := h.join()
    if jerr != noerr { return jerr }
    return io::print("total=" + total.to_str())
}
```

`std/sync` also provides channel-backed `Semaphore`, `Mutex`, `WaitGroup`, and `Once`. For lightweight concurrency (thousands of connections on a small OS worker pool), use `std/task`: `task::spawn(fn, args...)` returns the same `sync.handle` and shares `std/sync` channels, with cooperative yielding on channels, `join()`, `time::sleep()`, and Linux sockets — no `async`/`await` syntax required.

## Standard library (59 bundled modules)

Pleb ships a zero-dependency standard library organized in three tiers, with **320+ Lean-replayed laws**:

- **Tier 1 (Core):** `std`, `std/io`, `std/process`, `std/list`, `std/map`, `std/sync`, `std/task`, `std/hash`, `std/math/bits`, `std/unicode`, `std/utf8`, `std/bytes`, `std/str`, `std/json`, `std/sort`, `std/slices`, `std/maps`, `std/heap`, `std/strconv`, `std/flag`, `std/time`, `std/fmt`, `std/path`, `std/os`, `std/bufio`, `std/log`, `std/math`, `std/math/rand`.
- **Tier 2 (Networking, Crypto, Encodings, Archives):** `std/net`, `std/net/url`, `std/net/http`, `std/crypto/{rand,sha256,sha512,hmac,aes,chacha20,ed25519,p256,keys,tls}`, `std/encoding/{binary,hex,base64,csv,toml,json}`, `std/compress/{flate,zlib,gzip}`, `std/archive/{tar,zip}`.
- **Tier 3 (Application & UI):** `std/regexp` (linear-time Thompson NFA), `std/html`, `std/template`, `std/testing`, `std/image`, `std/image/png`, `std/window` (Linux X11 + headless RGBA framebuffer).

Browse complete API documentation and Verified Law Badges at `/pkg/`, or inspect programmatically with `pleb doc --format json --std`.

## Toolchain & package management

- `pleb check [-v | --certificates | --lint] [--format text|json] <file.pleb>... | --std` — typecheck, ownership-check, proof-check, and lint (`W101`–`W105`), with machine-readable JSON diagnostics via `--format json`.
- `pleb build <file.pleb> [-o out] [-O0|-O1|-O2] [--no-cache] [-l dir]` — compile native binaries (`< 50 ms` warm incremental builds at `-O0`, full optimizer at `-O1`/`-O2`).
- `pleb run <file.pleb> [args...]` — build and execute.
- `pleb fmt <file.pleb>...` — canonical atomic formatter (S7).
- `pleb test [--format text|json] [path...]` — run `law` proofs and `func test_*` suites in `*_test.pleb`, with structured JSON results via `--format json`.
- `pleb lsp` — built-in Language Server Protocol server over stdio (JSON-RPC 2.0, zero external dependencies): live diagnostics, hover with doc comments and verified law badges, go-to-definition, document symbols, formatting, and quick-fix code actions (`E005`, `E038`, `E302`).
- `pleb doc [path...] [--std] [--format html|json] [-o path]` — generate HTML or JSON documentation from `#` comments and laws.
- `pleb init [--ai] [--claude] [directory | module-path]` — create a v1 project or v2 `pleb.toml` module (`pleb init example.com/acme/app`). Pass `--ai` to scaffold `AGENTS.md` (and `--claude` for `CLAUDE.md`) pinned to `/llm/lang-brief.md`, `--format json` commands, and the law-first `pleb test` workflow.
- `pleb get <module>[@<version>]` — fetch modules over HTTP (`PLEB_PROXY`), resolve versions via deterministic **Minimal Version Selection (MVS)**, and record `h1:` SHA-256 tree hashes + `laws:` attestations in `pleb.sum`.
- `pleb mod <tidy|verify|vendor|graph|why <module>>` — sync dependencies, verify cryptographic + law integrity, vendor for air-gapped offline builds, and inspect the dependency graph.
