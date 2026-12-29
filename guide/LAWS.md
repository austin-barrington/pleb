# Laws

Unit tests check the inputs you write down. A `law` states a rule that holds for *every* possible input — every integer, every enum variant — and the compiler checks it at compile time with zero runtime overhead.

Most everyday rules need no proof syntax at all: write the rule like a small parameterized test, and run `pleb test`.

## Writing your first law

Suppose Rome passes a simple bread rule: anyone carrying `20` denarii or less gets free bread (`0`); everyone else pays `2`.

### 1. Start with a normal function and unit test

Save this as `bread.pleb` — notice the classic `< 20` vs. `<= 20` bug hiding on line 2:

```pleb
func bread_price(denarii: int) int {
    if denarii < 20 { return 0 }
    return 2
}

func test_bread_price() err {
    if bread_price(5) != 0 { return error("expected free bread") }
    if bread_price(50) != 2 { return error("expected 2 denarii") }
    return noerr
}
```

Both tests pass `pleb test bread.pleb`:

```text
PASS  test_bread_price
0 laws proved, 1 passed, 0 failed
```

### 2. State the rule as a law

Instead of guessing more test numbers, add the rule itself to `bread.pleb`:

```text
law free_bread_for_plebs(denarii: int) {
    if denarii <= 20 { bread_price(denarii) == 0 } else { true }
}
```

Now `pleb test bread.pleb` rejects the file before it can even run:

```text
bread.pleb:6:1: error E204: law free_bread_for_plebs has no proof (and could not be closed automatically)
   |
 6 | law free_bread_for_plebs(denarii: int) {
   | ^^^
   = add a proof block following this law
```

When `denarii` is `20`, `denarii < 20` is false, so `bread_price(20)` returns `2` instead of `0`. The rule doesn't hold for every input.

### 3. Fix the bug and run `pleb test`

Change `< 20` to `<= 20` and keep the laws right next to the function (you can add a second sanity rule like `bread_never_negative` too):

```pleb
func bread_price(denarii: int) int {
    if denarii <= 20 { return 0 }
    return 2
}

law free_bread_for_plebs(denarii: int) {
    if denarii <= 20 { bread_price(denarii) == 0 } else { true }
}

law bread_never_negative(denarii: int) {
    bread_price(denarii) >= 0
}

func test_bread_price() err {
    if bread_price(5) != 0 { return error("expected free bread") }
    if bread_price(50) != 2 { return error("expected 2 denarii") }
    return noerr
}
```

Running `pleb test bread.pleb` now succeeds:

```text
PROVED  free_bread_for_plebs
PROVED  bread_never_negative
PASS    test_bread_price
2 laws proved, 1 passed, 0 failed
```

`PROVED` means both rules hold for *every* integer (negative, `0`, `20`, millions) with zero runtime cost — and stay checked every time you run `pleb check` or `pleb test`.

## Everyday examples

### Bounds and idempotence

Percentage clamping should stay within `0..100`, and clamping twice should do nothing extra:

```pleb
func clamp_percent(p: int) int {
    if p < 0 { return 0 }
    if p > 100 { return 100 }
    return p
}

law clamp_percent_in_range(p: int) {
    clamp_percent(p) >= 0 && clamp_percent(p) <= 100
}

law clamp_percent_idempotent(p: int) {
    clamp_percent(clamp_percent(p)) == clamp_percent(p)
}
```

Configurable bounds work the same way — here, clamping a request timeout between `min_ms` and `max_ms`:

```pleb
func clamp_timeout(ms: int, min_ms: int, max_ms: int) int {
    if min_ms > max_ms { return min_ms }
    if ms < min_ms { return min_ms }
    if ms > max_ms { return max_ms }
    return ms
}

law timeout_stays_in_bounds(ms: int, min_ms: int, max_ms: int) {
    if min_ms <= max_ms {
        clamp_timeout(ms, min_ms, max_ms) >= min_ms && clamp_timeout(ms, min_ms, max_ms) <= max_ms
    } else {
        true
    }
}
```

### Permissions (RBAC)

Express access rules directly against your `choice` type so a future role or permission edit cannot silently widen access:

```pleb
choice Role {
    viewer,
    editor,
    admin,
}

func can_read(r: Role) bool {
    return case r {
        viewer => true,
        editor => true,
        admin => true,
    }
}

func can_delete(r: Role) bool {
    return case r {
        viewer => false,
        editor => false,
        admin => true,
    }
}

law only_admins_delete(r: Role) {
    if can_delete(r) { r == Role.admin } else { true }
}

law delete_implies_read(r: Role) {
    if can_delete(r) { can_read(r) } else { true }
}
```

### State machines

Lock down invalid transitions — for example, once an order ships, cancelling leaves it shipped:

```pleb
choice OrderState {
    pending,
    paid,
    shipped,
    cancelled,
}

func cancel_order(s: OrderState) OrderState {
    return case s {
        pending => OrderState.cancelled,
        paid => OrderState.cancelled,
        shipped => OrderState.shipped,
        cancelled => OrderState.cancelled,
    }
}

law shipped_cannot_be_cancelled(s: OrderState) {
    if s == OrderState.shipped { cancel_order(s) == OrderState.shipped } else { true }
}
```

### Rate limiting and admission control

Verify that refilling a token bucket never exceeds capacity and ignores negative refill amounts:

```pleb
func refill(tokens: int, added: int, cap: int) int {
    if cap < 1 { return 0 }
    if added < 0 { return tokens }
    if tokens + added > cap { return cap }
    return tokens + added
}

law refill_respects_cap(tokens: int, added: int, cap: int) {
    if cap >= 1 && tokens <= cap { refill(tokens, added, cap) <= cap } else { true }
}

law refill_ignores_negative_add(tokens: int, added: int, cap: int) {
    if cap >= 1 && added < 0 { refill(tokens, added, cap) == tokens } else { true }
}
```

Check admission gates against full queues and zero limits:

```pleb
func can_accept(active: int, limit: int) bool {
    if limit < 1 { return false }
    if active < 0 { return false }
    return active < limit
}

law never_accept_when_full(active: int, limit: int) {
    if active >= limit { !can_accept(active, limit) } else { true }
}

law never_accept_zero_limit(active: int) {
    !can_accept(active, 0)
}
```

### HTTP routes and status codes

Keep route tables, status codes, and write classification consistent across every variant:

```pleb
choice Route {
    health,
    list_users,
    create_user,
    not_found,
}

func status_code(r: Route) int {
    return case r {
        health => 200,
        list_users => 200,
        create_user => 201,
        not_found => 404,
    }
}

func is_write(r: Route) bool {
    return case r {
        create_user => true,
        health => false,
        list_users => false,
        not_found => false,
    }
}

law status_codes_valid(r: Route) {
    status_code(r) >= 200 && status_code(r) < 500
}

law writes_return_created(r: Route) {
    if is_write(r) { status_code(r) == 201 } else { true }
}
```

### Plan entitlements

Ensure every billing plan has positive seat capacity and gated features require the right tier:

```pleb
choice Plan {
    free,
    pro,
    enterprise,
}

func max_seats(p: Plan) int {
    return case p {
        free => 3,
        pro => 25,
        enterprise => 500,
    }
}

func allows_sso(p: Plan) bool {
    return case p {
        free => false,
        pro => false,
        enterprise => true,
    }
}

law every_plan_has_seats(p: Plan) {
    max_seats(p) >= 1
}

law sso_requires_enterprise(p: Plan) {
    if allows_sso(p) { p == Plan.enterprise } else { true }
}
```

### Safe division guards

Confirm fallback behavior when dividing by zero or negative counts:

```pleb
func avg_or_zero(total: int, count: int) int {
    if count <= 0 { return 0 }
    return total / count
}

law avg_zero_when_empty(total: int) {
    avg_or_zero(total, 0) == 0
}
```

## Laws vs. `func test_*`

Laws cover the **pure, loop-free** core of a module so checking stays fast and always terminates:

| Good fit for `law` | Good fit for `func test_*` |
|---|---|
| Pure functions without `for` loops | Functions with `for` loops (`E209`) |
| `int`, `bool`, `str`, `list<T>`, `opt<T>`, tuples, `choice`, `struct` | `map<K, V>` (`E208`), `float`, channels, threads |
| Bounds, permissions, state transitions, rate limits, route tables | Sockets, files, timers, crypto byte vectors, integration tests |

In practice, keep decision logic (clamping, permissions, validation, routing) in small pure helper functions with `law` checks beside them, and test the loop-heavy or I/O shell with `func test_*`.

## When the compiler asks for a proof

For most bounds, branch, and `choice` rules like the ones above, you never need to write a proof. If you write a law that needs structural induction over a `list<T>`, lemma reuse, or a manual case split, the compiler reports `E204` and you can opt into explicit proof steps or certificate replay — see [Proofs](PROOFS.md).
