# Laws & Proofs in Pleb

**The human reads the 3-line `law`. The LLM writes the implementation and `proof`. Lean `4.34.0` independently verifies both.**

Unit tests only check the inputs you thought to write. A Pleb `law` states a universal invariant over *all* inputs — every integer, every list, every enum variant — and the compiler checks the `proof` on every `pleb check`, with zero runtime overhead and guaranteed termination (`S3`).

---

## 1. The Human + LLM Workflow

When an LLM generates systems code, reviewing 200 lines of branching arithmetic and 300 lines of unit tests is slow and error-prone. With Pleb laws, you flip the review burden:

1. **You review the `law` (3–5 lines):** Does the stated invariant actually say what your domain requires? (e.g. *"clamping always stays in `[lo, hi]`"*, *"AABB overlap is symmetric"*, *"rate-limiter never allows negative remaining tokens"*.)
2. **The LLM writes the function and `proof`:** The compiler checks both structurally in milliseconds (`pleb check`). If a branch is missed or an edge case is wrong, `pleb check` rejects it with an exact diagnostic (`E201`–`E209`).
3. **Independent Lean `4.34.0` replay audits the compiler itself:** Running `pleb check --certificates` emits proof certificates that `KernelCheck.lean` replays from scratch using only `[propext, Classical.choice, Quot.sound]`. And `pleb.sum` records a `laws:` attestation for every dependency.

---

## 2. Anatomy of a `law` and `proof`

A `law` declares a universal boolean property — either in compact **test-like syntax** (`law name(x: T, y: U) { <goal> }`, with `proof` elided or `proof { auto }`) or in explicit quantifier + proof form (`law name { for x: T, y: U: <goal> } proof { ... }`):

```pleb
func clamp(x: int, lo: int, hi: int) int {
    if lo > hi { return lo }
    if x < lo { return lo }
    if x > hi { return hi }
    return x
}

# Compact test-like form: Pleb synthesizes explicit case splits and Lean 4.34.0 replays them.
law clamp_stays_in_bounds(x: int, lo: int, hi: int) {
    if lo <= hi { clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi } else { true }
}
```

Explicit `proof { ... }` gives full control for induction, lemma calls, or documenting branch structure:

```pleb
func clamp_exp(x: int, lo: int, hi: int) int {
    if lo > hi { return lo }
    if x < lo { return lo }
    if x > hi { return hi }
    return x
}

law clamp_exp_in_bounds {
    for x: int, lo: int, hi: int: if lo <= hi {
        clamp_exp(x, lo, hi) >= lo && clamp_exp(x, lo, hi) <= hi
    } else {
        true
    }
}
proof {
    case lo <= hi {
        case x < lo {
            done
        }
        case x >= lo {
            case x > hi {
                done
            }
            case x <= hi {
                done
            }
        }
    }
    case lo > hi {
        done
    }
}
```

Run `pleb test` on a `*_test.pleb` file to check both `PROVED` laws and `PASS`/`FAIL` runtime `test_*` functions in a single unified summary:

```text
PROVED  clamp_stays_in_bounds
PASS    test_clamp_integration
1 laws proved, 1 passed, 0 failed
```

### How to read that in 5 seconds
- **`for x: int, lo: int, hi: int:`** — holds for *every* arbitrary-precision integer (not just 64-bit, not just sample test cases).
- **`case ... { ... }`** — splits the proof into exhaustive sub-cases. Every branch must close with `done` (otherwise `E204: open branch`).
- **`done`** — instructs Pleb's symbolic reducer to unfold function definitions, simplify arithmetic/booleans under the branch's known facts, and verify the goal reduces to `true`.

---

## 3. Every Proof Tactic

Pleb's proof language is intentionally tiny — five moves cover all 376 laws across `std/*`, MVS package resolution, and the flagship apps.

### 3.1 `done` — Direct Reduction & Algebraic Normalization
For concrete identities, algebraic equalities (`x + y == y + x`), and short-circuiting safety guards (`x == 0 || 1 / x == 1 / x`), `done` alone closes the law:

```pleb
func add_score(score: int, delta: int) int {
    if delta <= 0 { return score }
    return score + delta
}

law score_additive_zero {
    for s: int: add_score(s, 0) == s
}
proof {
    done
}

law safe_division_guard {
    for x: int: (x == 0 || 1 / x == 1 / x) == true
}
proof {
    done
}
```

### 3.2 `case <pred> { ... }` — Boolean & Inequality Splits
When a function branches on `if`, mirror its branch condition with complementary `case` blocks:

```pleb
func max_int(a: int, b: int) int {
    return if a >= b { a } else { b }
}

law max_int_commutes {
    for a: int, b: int: max_int(a, b) == max_int(b, a)
}
proof {
    case a >= b {
        case b >= a {
            done
        }
        case b < a {
            done
        }
    }
    case a < b {
        done
    }
}
```

> **Tip (Guard-Shape Matching):** Match the exact comparison shape used in the function (`< 1` vs. `>= 1`, not `<= 0` vs. `>= 1`) so the symbolic reducer immediately fires the matching `if` branch.

### 3.3 `cases <val> { ... }` — Structural Case Analysis (`choice`, `bool`, `opt<T>`)
Use `cases` to split exhaustively over every variant of a `choice` (sum type):

```pleb
choice Route {
    health,
    tasks,
    not_found,
}

func route_status(r: Route) int {
    return case r {
        health => 200,
        tasks => 200,
        not_found => 404,
    }
}

law route_status_valid_http {
    for r: Route: route_status(r) >= 200 && route_status(r) < 500
}
proof {
    cases r {
        case health {
            done
        }
        case tasks {
            done
        }
        case not_found {
            done
        }
    }
}
```

### 3.4 `induct <val> { ... }` + `ih(...)` — Structural Induction (`list<T>`, `choice`, `int`)
For lists, recursive `choice`s, or integers, `induct` gives you an inductive hypothesis `ih(smaller)` that can only be applied to structurally smaller terms (`E201` rejects non-decreasing applications):

```pleb
law list_length_additive {
    for xs: list<int>, ys: list<int>: (xs + ys).len() == xs.len() + ys.len()
}
proof {
    induct xs {
        case nil {
            done
        }
        case cons(head, tail) {
            ih(tail)
            done
        }
    }
}
```

Induction also works on recursive `choice` types (`cases` without recursion, `induct` with `ih(child)`) and on `int` (`case zero`, `case positive(pred)`, `case negative(pred)`):

```pleb
choice Chain {
    end,
    link(Chain),
}

law chain_reflexive {
    for c: Chain: c == c
}
proof {
    induct c {
        case end {
            done
        }
        case link(prev) {
            ih(prev)
            done
        }
    }
}
```

### 3.5 Calling Previously Proved Lemmas
Any `law` proved earlier in the module can be invoked inside a later `proof` by name to introduce its equality into the current branch:

```pleb
law add_comm {
    for x: int, y: int: x + y == y + x
}
proof {
    done
}

law plus_one_comm {
    for n: int: n + 1 == 1 + n
}
proof {
    add_comm(n, 1)
    done
}
```

---

### 3.6 `auto` (and elided `proof`) — Bounded Guard-Splitting Synthesis
Omit `proof { ... }` altogether or write `proof { auto }` for laws that close by direct reduction, `bool`/`choice` `cases`, or `if`-guard splitting. The synthesizer is strictly S3-bounded and emits the **exact same elementary `case`/`cases`/`done` proof certificate** — so Lean `4.34.0` (`KernelCheck.lean`) verifies it with zero expansion of the trusted kernel:

```pleb
func abs_i(x: int) int {
    if x < 0 { return 0 - x }
    return x
}

law abs_i_spec(x: int) {
    if x < 0 { abs_i(x) == 0 - x } else { abs_i(x) == x }
}
proof {
    auto
}
```

> **Note:** An explicit empty `proof {}` is still rejected with `E204` (`proof branch has no closing step`). Use `proof { auto }` or omit the `proof` block when you want automatic synthesis.

## 4. Laws vs. Tests: The "Functional Core, Imperative Shell" Pattern

Pleb's proof kernel deliberately restricts laws to the **pure, loop-free fragment** so proof checking is always decidable (`S3`) and fast:

| What works in `law` / `proof` | What belongs in `pleb test` |
|---|---|
| Pure functions without `for` loops | Functions with `for` loops (`E209`) |
| `int`, `bool`, `str`, `list<T>`, `opt<T>`, tuples, `choice`, `struct` | `map<K, V>` (`E208`), `float`, channels/threads |
| Universal domain invariants (routing, rate-limiting, bounds, collision, version ordering, bit/header math) | Side effects: sockets, files, X11, timers, RFC/NIST crypto byte vectors, integration & soak tests |

**Best practice — split every real module in two:**
1. **Pure core (`*_laws.pleb` or pure helpers):** Put every decision rule, bounds check, state transition, header validator, and invariant in small loop-free functions with `law` / `proof` blocks right beside them.
   - See `examples/web-server/router_laws.pleb` & `limiter_laws.pleb` (`12` Lean-replayed laws).
   - See `examples/2d-game/physics_laws.pleb` & `grid_laws.pleb` (`15` Lean-replayed laws, including 8-variable universal `aabb_overlap_symmetric`).
   - See `hardening/mvs_laws.pleb` (`12` Lean-replayed Minimal Version Selection laws).
   - See `std/compress/zlib.pleb` (`19` Lean-replayed RFC 1950/1951 header & bit invariants).
2. **Thin imperative shell (`main.pleb`):** Calls those verified pure functions inside `for` loops, socket handlers, or game loops, and verifies end-to-end behavior with `pleb test`.

---

## 5. Exporting Certificates & Lean `4.34.0` Replay

You don't have to trust Pleb's compiler to trust your laws:

```sh
# 1. Check code and print proof certificates to stdout
pleb check --certificates my_laws.pleb

# 2. Replay certificates in Lean 4.34.0 (from the Pleb repo)
python3 hardening/emit-certificates.py "$(which pleb)" /tmp/certs
sh hardening/replay-certificates.sh /tmp/certs
```

`replay-certificates.sh` compiles `KernelRules.lean`, runs `KernelCheck.lean` over every `.cert` file, and asserts that `KernelRules.checkLaws_sound` depends **only** on `[propext, Classical.choice, Quot.sound]`.

---

## 6. Proof Error Reference (`E201`–`E209`)

| Code | Meaning | Fix |
|---|---|---|
| `E201` | Non-decreasing induction (`ih` called on non-smaller term) | Apply `ih(...)` strictly to a sub-term bound by `case cons(_, tail)` or `case positive(pred)` |
| `E202` | Undefined symbol in proof | Define the function or prove the lemma earlier in the file |
| `E203` | Proof reduction exceeded finite budget (`S3`) | Split into smaller helper lemmas or add an intermediate `case` split |
| `E204` | Open branch (cases are not exhaustive or missing `done`) | Cover the missing complement case (e.g. `a < b` alongside `a >= b`) and end each branch with `done` |
| `E205` | Mismatched goal (reduced to `false` or distinct term) | Check the law statement or function logic — the invariant may genuinely be false |
| `E206` | Law/binder mismatch (e.g. case binder shadows a `const`) | Rename the binder or instantiate the lemma with matching argument types |
| `E207` | Circular proof | Break the cycle with an earlier base lemma |
| `E208` | Law over partial/unsupported construct (e.g. unguarded `1/0`, `map`) | Guard divisors (`x == 0 \|\| ...`) or factor out pure core helpers |
| `E209` | Law references a function containing a `for` loop | Factor loop-free step/invariant logic into a pure helper function and test the loop shell |
