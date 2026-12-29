# Proofs

Most `law` declarations need no proof block — start with [Laws](LAWS.md) for everyday compile-time invariants.

This page is an optional reference for when the compiler cannot close a law automatically (`E204`), when you need structural induction over lists or recursive types, when you want to reuse earlier lemmas, or when you want to replay proof certificates independently in Lean `4.34.0`.

## Explicit syntax

The explicit form writes the universal quantifiers with `for` and follows the law with a `proof { ... }` block:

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

- `for x: int, lo: int, hi: int:` quantifies over all arbitrary-precision integers.
- `case <cond> { ... }` splits into exhaustive sub-cases. Every branch must close with `done` (`E204` otherwise).
- `done` unfolds definitions, simplifies arithmetic and booleans under the branch's known facts, and verifies the goal reduces to `true`.

## Tactics

### `done`

Closes goals that follow by direct reduction, algebraic equality, or short-circuiting guards:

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

### `case <pred> { ... }`

Splits on boolean or inequality conditions. Match the exact comparison shape used in the function (`< 1` vs. `>= 1`, not `<= 0` vs. `>= 1`) so the reducer fires the matching `if` branch directly:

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

### `cases <val> { ... }`

Splits exhaustively over every variant of a `choice`, `bool`, or `opt<T>`:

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

### `induct <val> { ... }` and `ih(...)`

Structural induction over `list<T>`, recursive `choice` types, or `int` (`zero`, `positive(pred)`, `negative(pred)`). `ih(...)` must be applied to a structurally smaller term (`E201` rejects non-decreasing calls):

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

Recursive `choice` example:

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

### Lemma reuse

Any `law` proved earlier in the same module can be called by name inside a later `proof`:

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

### `proof { auto }`

Omitting `proof` or writing `proof { auto }` runs bounded guard-splitting synthesis and emits the exact same elementary `case`/`cases`/`done` proof certificate checked by Lean `4.34.0`. An explicit empty `proof {}` is rejected with `E204`.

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

## Certificate export and Lean `4.34.0` replay

To verify laws independently of Pleb's compiler:

```sh
pleb check --certificates my_laws.pleb

# From the Pleb repository:
python3 hardening/emit-certificates.py "$(which pleb)" /tmp/certs
sh hardening/replay-certificates.sh /tmp/certs
```

`replay-certificates.sh` compiles `KernelRules.lean`, replays every `.cert` file with `KernelCheck.lean`, and checks that `KernelRules.checkLaws_sound` depends only on `[propext, Classical.choice, Quot.sound]`.

## Proof error reference (`E201`–`E209`)

| Code | Meaning | Fix |
|---|---|---|
| `E201` | Non-decreasing induction (`ih` called on non-smaller term) | Apply `ih(...)` to a sub-term bound by `case cons(_, tail)` or `case positive(pred)` |
| `E202` | Undefined symbol in proof | Define the function or prove the lemma earlier in the file |
| `E203` | Proof reduction exceeded finite budget | Split into smaller helper lemmas or add an intermediate `case` split |
| `E204` | Open branch (non-exhaustive cases or missing `done`) | Cover the missing complement case and end each branch with `done` |
| `E205` | Mismatched goal (reduced to `false` or distinct term) | Check the law statement or function logic — the invariant may be false |
| `E206` | Law/binder mismatch (e.g. case binder shadows a `const`) | Rename the binder or instantiate the lemma with matching argument types |
| `E207` | Circular proof | Break the cycle with an earlier base lemma |
| `E208` | Law over partial/unsupported construct (e.g. unguarded `1/0`, `map`) | Guard divisors (`x == 0 \|\| ...`) or factor out pure helper functions |
| `E209` | Law references a function containing a `for` loop | Factor loop-free logic into a pure helper and test the loop shell with `pleb test` |
