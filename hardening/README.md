# Compiler hardening

## Fuzz campaign

The three concurrent self-hosted mutation fuzz targets drive a built `pleb` executable directly (zero Rust/Cargo dependency):
- `parse_format`: asserts `pleb fmt` preserves the canonical span-independent AST (`pleb ast`) and is idempotent on a second pass.
- `type_checker`: asserts repeated `pleb check` runs are deterministic, return exit code 0 or 1 with empty stdout, and never crash or hang.
- `proof_checker`: asserts repeated `pleb check --certificates` runs are deterministic, emit no certificate on non-zero exit, and never crash or hang.

Run the campaign from a clean checkout with Python 3 and a self-hosted `pleb` executable, using a new output directory on a persistent volume outside the checkout.

```sh
python3 hardening/fuzz.py /path/to/campaign-evidence --pleb /path/to/pleb
```

Seeds live in `hardening/fuzz-seeds/` plus the portable corpora under `tests/corpus/`. The default is 2,592,000 seconds per target. Use `--seconds 15` for a smoke run. The runner records the checkout revision, whether it was clean, the `pleb` SHA-256, and the start time. Each target keeps a log, corpus, and crash artifacts. A crash, hang, or invariant violation stops the run and preserves its artifacts.

GitHub Actions runs a 15-second smoke pass against the built `linux-x86_64` Stage 2 compiler on pull requests. A continuous 30-day campaign needs a persistent host outside a single Actions job, whose duration is limited. [Actions limits](https://docs.github.com/en/actions/reference/limits)

## Benchmarks

```sh
python3 hardening/bench.py --pleb /path/to/pleb --samples 5
```

Requires a self-hosted `pleb` executable, Rust (for compiling `hardening/filter.rs` and `hardening/squares.rs`), and Go. The test builds and runs equivalent workloads, checks their output byte for byte, and reports median compile and execution times. Compile timings include the native linker and use warmed compiler caches. Runtime timings include process startup. The fixed workloads cover integer summation and list construction, filtering, and summation.

## Independent audit

The review guide is [AUDIT.md](AUDIT.md): the claims, the theorems behind each one, what is trusted, and the known gaps. The audit reviews the self-hosted compiler in `compiler/`, with particular attention to the graph and loan state in `compiler/ownership.pleb`, lowering to places and references in `compiler/ir.pleb`, `compiler/emit.pleb`, `compiler/emit_a64.pleb`, and `compiler/runtime/core_common.pleb`, `compiler/runtime/os_linux.pleb`, and the reduction, branch and induction rules in `compiler/proofs.pleb`. The historical Rust seed at `b3a81b32` (`src/ownership.rs`, `src/proof.rs`) is the original reference.

The initial implementation review and fuzz runs found the following issues. Each has a regression test on this branch.

| Finding | Fix and test |
|---|---|
| Reassigning an ancestor borrow could exclude its new loan from conflict checks. | Conflict exclusions identify the loan creation site and clear ancestry when a binding is overwritten. Regression tests reject overlap and allow reassignment when the child loan ends at its last use. |
| A line wrapped inside an existing continuation gained extra indentation on the first formatting pass. | Each wrap now uses the base block indent. See `wrapping_an_existing_continuation_keeps_its_base_indentation`. |
| Formatting a spaced chain of tuple projections made the lexer read adjacent selectors as a decimal. | Numeric selectors now end at the first nondigit. Decimal literals, selectors, and consecutive ampersands also retain their token boundaries. See `tuple_projection_chains_survive_formatting` and `formatter_keeps_single_ampersands_and_numeric_selectors_distinct`. |
| A constant initializer could call a function that reads the same constant. | Constant reads and initializer calls now participate in the call graph. The [control-flow corpus](../tests/corpus/control-flow.pleb.txt) covers cyclic and acyclic initializers. |
| Integer or byte division and remainder could terminate the process on zero. | The checker requires a nonzero divisor. Regression tests cover the diagnostic and a native program that handles zero through `err`. |
| The ownership checker keyed tuple selectors by spelling, so `&mut pair.0` and `&mut pair.00` were two live borrows of one slot (S1). The pinned seed has the same fix; the in-tree Rust checker still accepts this. | `compiler/ownership.pleb` keys a numeric selector by its index. See `selector-alias` in the [native suite](../compiler/check-native.sh). |
| The ownership and control-flow passes in `compiler/ownership.pleb` and `compiler/control.pleb` stop after a fixed step budget. A pass that ran out accepted the function, though part of it was never checked. The seed's loops have no budget. | A pass that stops with work left reports E203, as S3 in [SPEC.md](../SPEC.md) requires. [OwnershipFlow](proofs/OwnershipFlow.lean) assumes both worklists drained. |
| A loan path past 16 selectors was reset to the whole variable, and a later projection then narrowed it to the wrong field, so a second `&mut` of the same slot passed while the first was live (S1). The pinned seed and the in-tree Rust checker have the same fix. | `origins` keeps the first 16 selectors, an ancestor of the real place; `derive_names` in [OwnershipFlow](proofs/OwnershipFlow.lean) proves the loan always names the reference's place or a prefix of it. See `capped-path-alias` in the [native suite](../compiler/check-native.sh). |
| The operation graph ran a projection's index expressions before a temporary base, while the generated code runs the base first, so `give(x)[x[1]]` read `x` after the call moved it (S1). The seed has the same order. | A projection or index of a temporary, and a method on one, lower as the base and then the index; [OwnershipLowering](proofs/OwnershipLowering.lean) models the run order. See `temporary-base-order` in the [native suite](../compiler/check-native.sh). |
| The `check` cache key covers sources and imports but not the compiler, so a pass cached by an older checker survived a checker fix. | Closed: `compiler/tooling.pleb` now keys the cache by `raw::compiler_hash()` (`executable_hash()` in `compiler/runtime/os_linux.pleb`) in addition to sources and `cache_version`. |
| An assignment place made each object on its path unique, step by step, and evaluated each index key just before the step that used it. A key that stored a clone of the variable shared an object the walk had already made unique, so the next step saw a count of one and wrote into storage the clone also held. `x[0][keep(&mut y, x.clone())] = 5` changed `y` as well as `x` (S1). | `place` evaluates every index key first, in source order, then walks the place with no program code between its steps, as [NativeStorage](proofs/NativeStorage.lean) assumes. See `place-key-shares` in the [native suite](../compiler/check-native.sh). |
| A call returning several results, used as a single value (`l.push(two())`), was miscompiled and crashed at run time. The seed accepts it. | `take` in `compiler/ir.pleb` packs the results into a tuple. See `multi-result-argument` in the [native suite](../compiler/check-native.sh). |
| A constructor case in a proof bound its field names in the environment the goal is reduced in, so a field named like a module constant replaced the constant in the goal. With `const k = 0`, `cases b { case box(k) { done } }` proved the false law `unbox(b) == k` (S2). The pinned seed and the in-tree Rust checker have the same fix. | A case field may not share a constant's name (E206), so the goal means the same in every branch, as [KernelRules](proofs/KernelRules.lean) assumes. See `case-binder-constant` in the [native suite](../compiler/check-native.sh). |
| Two of the proof kernel's capped loops could end with work left and still accept, against S3. `require_sort` walked a choice again on every path to it, so a law binder whose choice nested 22 deep reached its million-step cap before the walk saw a `map` field, and the law passed. `run` stopped after 10⁹ tasks without checking the task stack was empty. The seed recurses without caps. | `require_sort` skips choices it has finished, so its walk is linear in the declarations, and both loops report E203 when the cap ends with work left. [KernelRules](proofs/KernelRules.lean) proves such a loop accepts only after draining, and that the loops that tick stop before their caps. See `deep-sort-field` in the [native suite](../compiler/check-native.sh). |

| `compiler/defaults.pleb::plan()` checked `results.len() == 1 && results[0] >= 0` after its 524,288-step loop without checking `tasks.len() == 0` (S3). | Now requires `tasks.len() == 0 && results.len() == 1 && results[0] >= 0` so budget exhaustion always rejects. |
| `compiler/ir.pleb` trial `place` probe rolled back `ctx.code`, `ctx.types`, and `ctx.pinned` but not `ctx.walks` or `ctx.synth`. | Now rolls back `ctx.walks` and `ctx.synth` as well so `checked_storage == 1` never retains a stale probe walk. |
| `hardening/check-proofs.sh` printed `#print axioms` output without mechanically checking it, and `emit-certificates.py` covered 20 laws only. | `check-proofs.sh` now runs a 4-tier parallel Lean DAG + parallel Bend suite and verifies all **77 theorems** use only `[propext, Classical.choice, Quot.sound]`; `emit-certificates.py` certifies **387 laws in 81 modules** with exact sorted law-name matching. |
| S1 seam between `OwnershipFlow` and `NativeStorage`, closed-channel E037 analysis, and Phase 2–4 runtime primitives lacked formal Lean models and anti-drift locks. | Added `ChannelSafety.lean`, `S1Composition.lean`, concurrency/boundary extensions in `NativeStorage.lean` (`no_ref_across_boundary`, `channel_send_sound`, `channel_recv_sound`, `thread_spawn_sound`, `drop_sync_sound`), `check-citations.py` + `citations.lock.json`, `check-s3-budgets.py`, `VerifyOwnershipOracle.lean` / `check-ownership-oracle.py` (1,200/1,200, 0 diffs), `test-broken-kernel.py`, and `--jobs` + S7 canonical confluence in `fuzz.py`. |

The Phase 5 audit closed the open items above against Lean 4.34.0 and Bend `6180be5b` across both `linux-x86_64` and `linux-aarch64`. [Audit guide and record](AUDIT.md) · [Specification](../SPEC.md)

## Linux ownership and native storage

Linux x86-64 and Linux ARM64 (`linux-aarch64`) builds (as well as Windows PE32+ and macOS Mach-O64 cross-builds) use the per-function native backend. `compiler/ir.pleb` lowers each function to a small IR, `compiler/emit.pleb` emits x86-64, `compiler/emit_a64.pleb` emits AArch64, and the runtime is ordinary Pleb in `compiler/runtime/core_common.pleb` + `compiler/runtime/os_{linux,windows,macos}.pleb`. [SPEC.md](../SPEC.md) and [AUDIT.md](AUDIT.md) turn the points below into formal proof obligations.

**Values.**
- Every value is a tag word and a payload word: ints, bytes, bools, floats (`tag_float = 4`), and function addresses (`tag_fn = 15`) are immediate; strings, errors, tuples, lists, maps, structs, choices, options (`5..12`), channels (`tag_channel = 16`), and thread handles (`tag_thread = 17`) point at heap objects.
- Heap objects carry a reference count, and a negative count marks a static object that is never freed. Channels and thread handles use atomic reference counting (`lock xadd` on x86-64, `ldaxr`/`stlxr` on AArch64) and are destroyed via `drop_sync`. Ints outside 64 bits are never-freed bignums.
- Slots of int, byte, bool, float, and `func(...)` type skip reference counting. Every other slot retains what it stores and releases what it overwrites. A function's slots are released when it returns.

**Sharing and writes.**
- Shared objects are never written in place. A write reaches an object only through `unique()`, which copies the object when another reference exists and installs the copy in the cell being written.
- Assignment to a name, field or index, and every mutating method (`push`, `pop`, `put`, `delete`, `reverse`, `sort`), go through `unique()` (with `sort_list` sorting into a fresh `rc == 1` list and leaving the receiver unchanged on comparator error), so a value held elsewhere never changes. Programs observe value semantics whatever the aliasing.

**Borrows.**
- A shared borrow `&x` does not create a reference: it evaluates `x` as a value, which shares its object by reference count. A write through a shared borrow therefore cannot be expressed.
- `&mut x` of a name is the address of `x`'s 16-byte frame slot, tagged `tag_ref`. `&mut` of a projection evaluates index keys first and walks `place_field`/`place_index` with `unique()` and no intervening program code. `load-ref` reads through it, and `store-ref` retains the new value, releases the old one and stores. `contains_reference` prevents `tag_ref` from crossing channel or thread boundaries.
- Assignment places and mutating methods use `place_field` and `place_index`. They make the containing object unique and return a reference to the field or element inside it.

**What the S1 argument needs.**
- A `tag_ref` names a frame slot or an object interior. It must not outlive that frame, or the object's last reference: no reference may be returned, stored in a value, or used after the call that received it returns.
- Two live `&mut` references must not name overlapping storage. The ownership checker's place keys must therefore match the storage selected: one key per tuple slot whatever its spelling, and one conservative key for all indices of a list.
- Reference counts must never fall below the number of live references, including across `unique()`, `store-ref`, calls and returns.
- A read after a move must never be compiled. Moves are enforced only by the checker, because a moved slot keeps its old value.

### Storage refinement

[NativeStorage](proofs/NativeStorage.lean) models the backend's storage and proves that it simulates value semantics. Each definition names the code it models.

**The model.**
- A cell holds an immediate or a pointer to a heap object. An object has a count, a static flag, a kind (its tag and header words) and its values. The cells of every live frame form one list, so a `&mut` root is just another cell.
- A cell denotes an abstract value: an immediate, or a node with the object's kind and the values its own values denote.
- `Inv` is the invariant. Every non-static object's count equals the references to it from cells, from other objects and from values still waiting to be released. Static objects hold no values, and every reference points at a live object.

**What is proved.** Each theorem keeps `Inv` and states what each cell then denotes:

| Theorem | Operation | Result |
|---|---|---|
| `inv_retain` | `rt.retain` on any list of values | The values are counted as new references. |
| `drain_sound` | `rt.release`, including the recursive release of a freed object's values | No cell's value changes. |
| `drain_exists` | `rt.release` | Release always terminates. |
| `alloc_sound` | `rt.alloc` and `record` | The new object denotes its values, and no cell changes. |
| `store_sound` | `assign`, `copy`, `const`, `str` and `load-ref` | Exactly the written cell changes, to the stored value. |
| `move_sound` | `move` | The value passes from one slot to the other without being counted twice, and the source reads unit. |
| `push_sound`, `pop_sound` | A call's zeroed slots, and `return`, which releases the frame | The caller's cells are unchanged. |
| `write_sound` | `store-ref` through a place, and the mutating methods | See below. |

**Writes through a place.** `uroot_sound`, `uslot_sound` and `walk_sound` follow `unique()` at the root cell and at every `place_field` or `place_index` step, in both cases: an object with count one is kept, and any other object is copied. The walk ends with a chain from the root cell to the place's object. Each object on the chain has count one, and nothing outside the chain points into it, neither a cell nor any other object. `write_sound` then gives the place's object its new values, retaining them and releasing the old ones. It proves that the counts stay exact and that the abstract machine sees exactly the edit of the root cell's value at the place. No other cell's value changes, whatever was shared before the walk.

`write_sound` has one side condition: no new value may point at an object on the chain. `avoid_end`, `avoid_cell` and `avoid_outside` discharge it for the object's own old values, for values held in any other cell, and for values of objects off the chain. The one remaining source is a read of the written place's own path without `clone`. The checker treats such a read as a move, and a write beneath a moved place is rejected (E038). A cloned value is counted, so the chain object it shares has count two and `unique()` copies it.

**Assumptions.** These come from the checker and the lowering, not from the storage model:
- No program code runs between the steps of a walk, or between the walk and the write. `place` evaluates the index keys first and the value before the place. A mutating method's arguments run between the walk and the call, and E032 rejects arguments that read the receiver.
- A `&mut` cell never outlives its frame. References cannot be returned or stored in values. The ownership checker rejects an owner that ends under a live borrow, which [OwnershipFlow](proofs/OwnershipFlow.lean) proves.
- Bignums and string constants are static, as the model's static flag says. Float and int slots are not counted, as in `counted`.

**Checking build.** `const checked_storage` in `compiler/ir.pleb`, `compiler/emit.pleb`, and `compiler/emit_a64.pleb` is 0. Setting it to 1 in all three builds a compiler whose programs check the invariant while they run:
- `rt.retain` and `rt.release` fault on an object whose count is already zero.
- `rt.free` never reuses a block. It writes a zero count into it, so a stale reference faults at its next retain or release.
- Before each `store-ref` through a place, and before each mutating method on one, `check_step` re-reads every step of the walk. Each object on the path must still have count one, and each step's reference must lie among that object's values. `check_stored` faults if a value being stored is an object on the path.

[`check-storage.sh`](check-storage.sh) builds the checked compiler with a Stage 2 on either `linux-x86_64` or `linux-aarch64`. It then has the checked compiler compile itself, checks that a second round reproduces it byte for byte, and runs portable conformance and the native suite with it. A local run passes in 12 minutes on x86-64 (8.4 minutes on native ARM64). Because no block is reused, the checked compiler peaks at 15.7 GB while it builds itself. The CI job's swap covers this. `linux-self-host` runs the script after the native suite.

## Historical action backend notes (retired in Phase 6)

*Historical record:* Early R10 builds used an action-table backend (`compiler/lower.pleb`, `compiler/runtime_entry.pleb`, `compiler/runtime_string.pleb`) before all five `v1.0` targets (`linux-x86_64`, `linux-aarch64`, `windows-x86_64`, `macos-aarch64`, `macos-x86_64`) migrated to the unified per-function backend (`compiler/ir.pleb`, `compiler/emit.pleb`, `compiler/emit_a64.pleb`). The historical regression coverage referenced below remains active in [compiler/check-native.sh](../compiler/check-native.sh) and [tests/corpus/ownership.pleb.txt](../tests/corpus/ownership.pleb.txt) against [SPEC.md](../SPEC.md).

## Proof models

The models predate the per-function backend and the ported proof kernel. This table records what each one still says about the current compiler.

| Model | Describes | Status |
|---|---|---|
| [PlaceOverlap](proofs/PlaceOverlap.lean) and [place-overlap](proofs/place-overlap.bend) | Disjointness of abstract places, with the `.0`/`.00` counterexample. | Current for the place keys of `compiler/ownership.pleb`, which now resolve tuple selectors. |
| [OwnershipFlow](proofs/OwnershipFlow.lean), [OwnershipWorklist](proofs/OwnershipWorklist.lean) and [ownership-flow](proofs/ownership-flow.bend) | The forward dataflow of `compiler/ownership.pleb`, rule by rule: moved places, loans, reborrows, liveness of holders, joins. `accepted_paths_safe` proves that a fixed point with no errors makes every path through the operation graph pass the S1 checks against that path's exact state. `merge` rejects a live reference with a loan entry on one side of a join only, and one with shared loans on one side and mutable ones on the other. So the proof needs no assumption that lowering binds every reference before use, or that it keeps each reference's mutability. `analyze_sound` shows that the worklists in `analyze` reach such a fixed point whenever they drain. Bend checks the core of that step: each check fails on a larger state whenever it fails on a smaller one, and tuple selectors that name one slot conflict. | Current. Joined end-to-end with `NativeStorage` in [S1Composition](proofs/S1Composition.lean). |
| [OwnershipLowering](proofs/OwnershipLowering.lean) | The lowering of `compiler/ownership.pleb`: every statement form, including the three `for` forms, and every expression form, including short-circuit operators, `if` expressions, `case` and calls with receivers and reference arguments, in the order the generated code runs. `lowered_runs_walk` proves that every run, cut off at any point, performs the operations along some walk from the graph's entry, so `accepted_paths_safe` covers it. | Current. Channel operations are `nop` in the model. |
| [MovedPlace](proofs/MovedPlace.lean) and [moved-place](proofs/moved-place.bend) | Which moved facts a write clears. | Current for the checker's rule. Its evaluation-order assumption describes the action backend. |
| [ProjectedStorage](proofs/ProjectedStorage.lean) and [projected-storage](proofs/projected-storage.bend) | The result of a projected write. | The result is still the specification. The mechanism it assumes, rebuilding the value and publishing it once, is the action backend's; the per-function backend writes in place after `unique()`. |
| [TypedDone](proofs/TypedDone.lean), [DoneEncoding](proofs/DoneEncoding.lean), [DecimalAtoms](proofs/DecimalAtoms.lean) and [typed-done](proofs/typed-done.bend) | `done` over literals, equality and `+ 0`. | Historical. `compiler/proofs.pleb` now ports the seed's whole kernel, which [KernelRules](proofs/KernelRules.lean) models. |
| [GoalStack](proofs/GoalStack.lean) and [goal-stack](proofs/goal-stack.bend) | The old Linux compiler's arena evaluator for `done`. | Historical. The current kernel runs a different task machine. |
| [KernelRules](proofs/KernelRules.lean) and [kernel-rules](proofs/kernel-rules.bend) | The proof kernel of `compiler/proofs.pleb`, rule by rule. A big-step semantics of the loop-free fragment, with unbounded `int`, `bool`, `str`, lists, options, tuples, choices, calls of definitions and `filter`, and a meaning for the kernel's terms. Each reduction rule (`expr`, `call`, `flow`, `operator`, `append`, `filter`, `sort_ints`, `list_fold`) and each proof rule (`equal`, `proves`, steps, lemmas, `ih`, boolean and constructor cases, induction) is a theorem; `law_valid` turns a closed proof into the law's validity. Normal forms are unique: `intern` is faithful hash-consing, and terms derived for one expression have one meaning. The capped loops accept only after draining, and the ones that tick never reach their caps. Bend checks the value-level facts the rules rest on and the loop bounds. The file's header lists where the model and the kernel differ. | Current. |
| [KernelCheck](proofs/KernelCheck.lean) | Replays the kernel's certificates. A certificate is the module the kernel read; the checker reduces and checks each law's proof again with rules built from KernelRules' theorems, and `checkLaws_sound` proves every law it accepts is valid. CI emits a certificate for every accepted law in the standard library and the bootstrap corpora ([emit-certificates.py](emit-certificates.py)) and replays them all ([replay-certificates.sh](replay-certificates.sh)), so a kernel bug that accepts a false law fails CI. Reading a certificate into the Lean syntax is trusted. | Current. |
| [NativeStorage](proofs/NativeStorage.lean) | The per-function backend's storage: tagged cells, counted heap objects (including packed `list<byte>` `packed_list_no_ref`, atomic channels, and thread handles), retain and release, the IR operations, `unique()` and writes through places. See [Storage refinement](#storage-refinement). | Current. |
| [ChannelSafety](proofs/ChannelSafety.lean) | Closed-channel must-analysis (`E037` intersection joins in `compiler/ownership.pleb`), proving `channel_must_closed_exact` and `channel_paths_safe`. | Current. |
| [S1Composition](proofs/S1Composition.lean) | End-to-end S1 composition joining `OwnershipLowering`, `OwnershipWorklist`, `ChannelSafety`, and `NativeStorage` via `Refines` (`s1_end_to_end_sound`). | Current. |
| [VerifyOwnershipOracle](proofs/VerifyOwnershipOracle.lean) | Executable Lean reference borrow checker cross-checked against `pleb check` across 1,200 generated multi-category CFG programs ([check-ownership-oracle.py](check-ownership-oracle.py)). | Current. |

### Projected-place proof

The Lean and Bend models compare an abstract place with concrete locations in a rooted storage tree. They check that a pair classified as disjoint cannot denote equal or ancestor-related locations when equal roots identify the same storage and named selectors resolve consistently in its layout. A list index in the abstract model can stand for any concrete index. Both models include the counterexample for comparing the spellings `.0` and `.00` as distinct tuple slots. The checker must use the resolved tuple index as its place key. [Lean model](proofs/PlaceOverlap.lean) · [Bend model](proofs/place-overlap.bend)

Run Lean 4.34.0 on `hardening/proofs/PlaceOverlap.lean`. Run Bend 2.0.40 on `hardening/proofs/place-overlap.bend` with `--verdict`. The ownership theorem still requires a correspondence between these logical locations and the compiler's bindings, reborrows, moves, and native storage.

### Moved places and reinitialization

The moved-place model checks which ownership facts a write can clear. A write to a named place restores that place and its descendants. The checker retains moves of ancestors and siblings, and writes through an unknown list index leave every moved fact in place. The compiler obtains the destination type from its layout, evaluates the assigned value, evaluates the indices from left to right, then checks the current moved and loan facts and writes to the current root. The model assumes those final checks identify stable storage. [Lean model](proofs/MovedPlace.lean) · [Bend model](proofs/moved-place.bend)

Compile `PlaceOverlap.lean` to a `PlaceOverlap.olean` in a temporary directory, then run Lean on `MovedPlace.lean` with that directory in `LEAN_PATH`. Run Bend on `moved-place.bend` with `--verdict`.

### Projected storage updates

Lean verifies that a successful projected write updates the selected value, preserves disjoint siblings and other roots, and publishes no update if the selected path fails. The input store already includes changes made while evaluating the right-hand side and indices. Bend verifies lookup at the selected slot and at every other slot after a checked update. These results assume stable root identity, a consistent layout and a single final publication of the rebuilt value. The native emitter still rejects some valid assignments with pending I/O in the right-hand side or index. Native scheduling, aliases and allocation remain open parts of S1. [Lean storage model](proofs/ProjectedStorage.lean) · [Bend update model](proofs/projected-storage.bend)

### Typed equality and `done`

The old Linux compiler checked decimal integer and Boolean literals, integer and Boolean binders, grouping, equality or inequality of two literals or the same atom, and addition with literal integer zero. A terminal `done` accepted only a goal that reduced to literal true. Lean proves preservation for those reductions under arbitrary assignments to the binders and relates normalized decimal digits to integers. Bend checks the arithmetic, equality and closure rules. The stack model connects a successful bounded evaluation of a well-formed arena to that normalizer, including operand order and the fuel used by a grouped binary goal. [Lean evaluator](proofs/GoalStack.lean) · [Bend scheduling rules](proofs/goal-stack.bend) The current kernel adds definition unfolding, case splits and induction; [KernelRules](proofs/KernelRules.lean) proves its rules. [Compiler](../compiler/proofs.pleb) · [Lean semantics](proofs/TypedDone.lean) · [Decimal encoding](proofs/DoneEncoding.lean) · [Bend rules](proofs/typed-done.bend)

With Lean 4.34.0 and Bun 1.3.3 on PATH, run `hardening/check-proofs.sh /path/to/bend` using Bend revision `6180be5b21c4af6895395b27ad3cde026909364e`. The Linux CI job runs the same script, including Bend's verdict kernel. [Workflow](../.github/workflows/hardening.yml)
