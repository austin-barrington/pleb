# The standard library

`std/*` ships 59 bundled zero-dependency modules written in Pleb (`326` Lean-replayed laws), checked by the same compiler. Browse the complete 59-module API reference and Verified Law Badges at [`/pkg/`](https://pleblang.org/pkg/) or inspect any module locally with `pleb doc --std`. The tables below summarize the prelude and core foundational primitives.

## `std` — prelude

Available in every file without import.

| Item | Type | Description |
|------|------|-------------|
| `noerr` | `err` | the success value |
| `error(fmt, ...)` | `err` | construct a failure; `fmt` is printf-style |
| `opt.none` | `opt<T>` | absent value |
| `opt.some(v)` | `opt<T>` | present value |
| `.is_some` | field on `opt` | `bool` |
| `.value` | field on `opt` | the contained value (only when `is_some`; compiler-enforced) |
| `v.clone()` | same as `v` | deep copy, if the type has one |
| `join(f, g, h, ...)` | composition of fallible functions | see GUIDE.md §Errors |

## `std/io`

| Function | Signature | Description |
|----------|-----------|-------------|
| `print` | `print(s: str) err` | write to stdout, newline-terminated |
| `eprint` | `eprint(s: str) err` | write to stderr |
| `input` | `() (str, err)` | read one line from stdin |
| `read_file` | `(str) (str, err)` | read a whole file |
| `write_file` | `(str, str) err` | write a file (create or truncate) |
| `create_bytes` | `(str, list<byte>) err` | create a binary file, failing if the path already exists |
| `create_executable` | `(str, list<byte>) err` | create a binary file and grant the owner execute permission on Unix |
| `append_file` | `(str, str) err` | append to a file |
| `exists` | `(str) bool` | file or directory exists |
| `canonical_file` | `(str) (opt<str>, err)` | resolve a regular file to an absolute path, following symlinks |
| `remove` | `(str) err` | delete a file |
| `rename` | `(str, str) err` | atomically rename or replace a file on the same filesystem |
| `create_dir` | `(str) err` | create one directory, failing if the path already exists |
| `remove_dir` | `(str) err` | delete an empty directory |
| `list_dir` | `(str) (list<str>, err)` | the names in a directory, sorted by their bytes, without `.` and `..` |
| `kind` | `(str, bool) str` | `"file"`, `"dir"`, `"link"`, `"other"`, or `""` when nothing is there; `true` follows a final symlink |

## `std/process`

| Function | Signature | Description |
|----------|-----------|-------------|
| `args` | `() (list<str>, err)` | command-line arguments after the executable name, with an error for invalid UTF-8 |
| `paths` | `(str) (list<str>, err)` | read the named environment variable as a platform-separated path list, omitting empty entries |
| `current_dir` | `() (str, err)` | the absolute working directory |
| `run` | `(str, list<str>) (int, err)` | run a program with these arguments and the same standard streams, and wait; the status is its exit code, or 128 plus the signal that ended it |
| `output` | `(str, list<str>) (int, str, str, err)` | like `run`, with empty input, returning the status, stdout and stderr; invalid UTF-8 becomes U+FFFD |
| `exit` | `(int) err` | end the process with a status from 0 to 255; returns only an error for an out-of-range status |

## `std/list`

`list<T>` is an ordered, growable sequence. It owns its elements.

| Method | Signature | Description |
|--------|-----------|-------------|
| `push` | `xs.push(v: T)` | append; moves `v` in |
| `pop` | `xs.pop() opt<T>` | remove and return last; `opt.none` if empty |
| `head` | `xs.head() opt<T>` | first element, no removal |
| `len` | `xs.len() int` | number of elements |
| `get` | `xs.get(i: int) opt<T>` | index with bounds check |
| `contains` | `xs.contains(v: T) bool` | membership (uses `==`) |
| `slice` | `xs.slice(a: int, b: int) list<T>` | copy of `xs[a:b]` |
| `map` | `xs.map(f: func(T) U) list<U>` | transform each element |
| `filter` | `xs.filter(p: func(T) bool) list<T>` | keep elements where `p` is true |
| `reduce` | `xs.reduce(z: U, f: func(U, T) U) U` | fold |
| `sum` | `xs.sum() int` | sum of elements (compiler builtin; exempt from E106/E209) |
| `reverse` | `xs.reverse()` | in-place reversal |
| `sort` | `xs.sort(f: func(T, T) int) err` | stable in-place sort with a consistent comparator |
| `sort_ints` | `list::sort_ints(list<int>) list<int>` | stable sort using ascending integer order |
| `clone` | `xs.clone() list<T>` | deep copy (requires `T.clone`) |

Laws (checked):

```
law len_push {
    for values: list<int>, value: int: append(values, value).len() == values.len() + 1
}
law filter_preserves_order {
    for first: list<int>, second: list<int>: filter_positive(first + second) ==
        filter_positive(first) + filter_positive(second)
}
```

A comparator must return a deterministic, side-effect-free sign for each pair. Negative means earlier, zero means equivalent, and positive means later. The signs must define a total preorder: self-comparison is zero, reversing arguments reverses the sign, and the ordering and equivalence classes are transitive. The bootstrap checks the observed comparisons on the input and returns an `err` without changing the list if it detects an inconsistent ordering.

The checked law uses the fixed ascending integer ordering.

```pleb
law sort_is_idempotent {
    for values: list<int>: sort_ints(sort_ints(values)) == sort_ints(values)
}
```

## `std/map`

`map<K,V>` is a key-value store. Keys must implement `hash` and `==`.

| Method | Signature | Description |
|--------|-----------|-------------|
| `get` | `m.get(k K) opt<V>` | lookup |
| `put` | `m.put(k K, v V)` | insert or overwrite; moves `v` in |
| `delete` | `m.delete(k K) opt<V>` | remove and return the old value |
| `keys` | `m.keys() list<K>` | all keys (order unspecified) |
| `values` | `m.values() list<V>` | all values (order unspecified) |
| `len` | `m.len() int` | number of entries |
| `clone` | `m.clone() map<K,V>` | deep copy |

## `std/str`

`str` is an immutable UTF-8 sequence. String operations return new strings.

| Method | Signature | Description |
|--------|-----------|-------------|
| `len` | `s.len() int` | number of bytes |
| `chars` | `s.chars() list<str>` | split into Unicode scalars |
| `bytes` | `s.bytes() list<byte>` | copy the UTF-8 bytes |
| `slice` | `s.slice(a int, b int) str` | byte slice (must be on char boundaries, else E009) |
| `split` | `s.split(sep str) list<str>` | split on separator |
| `join` | `join(sep str, xs list<str>) str` | (free function) |
| `contains` | `s.contains(sub str) bool` | substring test |
| `starts_with` | `s.starts_with(p str) bool` | prefix test |
| `ends_with` | `s.ends_with(p str) bool` | suffix test |
| `to_int` | `s.to_int() opt<int>` | parse; `opt.none` on failure |
| `to_float` | `s.to_float() opt<float>` | parse |
| `to_upper` | `s.to_upper() str` | Unicode case map |
| `to_lower` | `s.to_lower() str` | Unicode case map |
| `trim` | `s.trim() str` | remove surrounding whitespace |
| `repeat` | `s.repeat(n int) str` | concatenate `n` times |

Conversion to `str` is total: every primitive and container has a `to_str()` in its module.

`int.to_byte()` returns an `opt<byte>` containing the value when it fits in the range 0 through 255.

## `std/time`

| Item | Type / Signature | Description |
|------|------------------|-------------|
| `now` | `() (int, err)` | unix epoch seconds |
| `now_ns` | `() (int, err)` | unix epoch nanoseconds |
| `sleep` | `(dur) err` | block for a duration |
| `dur` | `dur(int, unit)` | duration constructor |
| `unit` | `choice { ns, us, ms, s, min, hr }` | time units |

## `std/sync`

| Item | Signature | Description |
|------|-----------|-------------|
| `channel` | `channel<T>(buf int) sync.channel<T>` | buffered channel |
| `ch.send` | `(v T) err` | send; moves `v`; `err` if closed |
| `ch.close` | `() err` | close; no more sends |
| `ch.recv` | `() (T, err)` | receive; blocks until a value or close |
| `ch.open` | `() bool` | not yet closed |
| `ch.len` | `() int` | buffered count |
| `spawn` | `(func(...), args...) sync.handle` | start a thread |
| `h.join` | `() (value, err)` | block until thread ends |

Channels are the only sharing primitive. See GUIDE.md §Concurrency.

## `std/task`

| Item | Signature | Description |
|------|-----------|-------------|
| `spawn` | `(func(...), args...) sync.handle` | start a cooperative M:N task on the worker pool |
| `yield_now` | `()` | yield the current task to other runnable tasks |
| `workers` | `() int` | active OS worker count (`0` before first `task::spawn`) |

Tasks reuse `sync.handle`, `E033` borrow exclusion, and `std/sync` channels; channels, `join()`, `time::sleep()`, and Linux sockets park tasks cooperatively.

## `std/hash`

| Function | Signature | Description |
|----------|-----------|-------------|
| `hash_str` | `(str) int` | universal hash of a string |
| `hash_int` | `(int) int` | universal hash of an int |
| `hash_bytes` | `(list<byte>) int` | universal hash of a byte sequence |

Hashes are stable within a single process run, not across runs.
Hashes in `std/hash` are not cryptographic; for cryptographic hashing and AEAD/signatures, use `std/crypto/{sha256,sha512,hmac,aes,chacha20,ed25519,p256}`.

## `std/json`

JSON values are a closed sum type:

```
choice json {
  jnull
  jbool (bool)
  jnum  (float)
  jstr  (str)
  jarr  (list<json>)
  jobj  (map<str, json>)
}
```

| Function | Signature | Description |
|----------|-----------|-------------|
| `parse` | `(str) (json, err)` | JSON text to `json`; `err` if malformed |
| `stringify` | `(json) (str, err)` | `json` to JSON text. Returns `err` for NaN and infinity. |

Because `json` is closed, every case is reachable in a `match` and the compiler enforces exhaustiveness. No `any` type is involved.

## `std/fmt`

| Function | Signature | Description |
|----------|-----------|-------------|
| `sprintf` | `(fmt str, ...) (str, err)` | `error()`-style formatting into a string |
| `pad` | `(s str, n int, c str) str` | left-pad to `n` bytes using repetitions of `c` |
| `indent` | `(s str, n int) str` | indent every line by `n` spaces |

Padding repeats the fill string and uses a prefix of the last repetition. If the remaining byte width would split a UTF-8 character, spaces fill that remainder. Text already at or above the requested width, or text with an empty fill string, is returned unchanged.

## Writing your own library

A library is a directory of `.pleb` files. There is no build manifest beyond `pleb.toml`:

```toml
[package]
name    = "mathx"
version = "0.1.0"

[deps]
utility = { path = "../utility" }
```

Other programs import it with `import mathx/fib` (module path = directory + file, minus the `.pleb`). The compiler resolves local dependencies from `pleb.toml` and from the `PLEB_PATH` environment variable.


Dependency paths are relative to the declaring manifest and may identify a package directory or a single `.pleb` file. `import utility/math` loads `math.pleb` in that package, then `math::add(1, 2)` calls an exported function. The resolver searches the local package and `PLEB_PATH` for imports without a manifest entry. Separate paths in `PLEB_PATH` with the platform's path-list separator.

Functions, structs, choices, type aliases, and constants declared at top level are exported across modules (`module::Name` / `module::fn(...)`). For transitive multi-module dependency management with Minimal Version Selection and `pleb.sum` (`h1:` + `laws:` attestations), use `pleb init <module-path>`, `pleb get`, and `pleb mod tidy`.
