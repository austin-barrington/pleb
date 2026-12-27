#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 <Bend 2 source checkout>" >&2
    exit 2
fi
bend_root=$(CDPATH="" cd -- "$1" && pwd -P)
proofs=$(CDPATH="" cd -- "$(dirname -- "$0")/proofs" && pwd -P)
test -f "$bend_root/bend2/main.ts"
jobs="${PLEB_PROOF_JOBS:-4}"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pleb-proofs.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 1' HUP INT TERM

export LEAN_PATH="$scratch"
PLEB_PROOF_LEAN=$(command -v lean)
export PLEB_PROOF_LEAN
export PLEB_BEND_KERNEL="$bend_root/bend2/bendtt.lean"
export BEND_NO_TELEMETRY=1
export BENDTT="$scratch/bendtt"
cat > "$BENDTT" <<'KERNEL'
#!/bin/sh
exec "$PLEB_PROOF_LEAN" -j 1 --run "$PLEB_BEND_KERNEL" "$@"
KERNEL
chmod +x "$BENDTT"

run_lean_job() {
    name="$1"
    shift
    out="$scratch/out-$name.log"
    if ! lean -j 1 "$@" > "$out" 2>&1; then
        echo "=== FAILED: $name ===" >&2
        cat "$out" >&2
        return 1
    fi
}

run_tier() {
    pids=""
    failed=0
    active=0
    for spec in "$@"; do
        name="${spec%%:*}"
        args="${spec#*:}"
        # shellcheck disable=SC2086
        run_lean_job "$name" $args &
        pids="$pids $!"
        active=$((active + 1))
        if [ "$active" -ge "$jobs" ]; then
            for pid in $pids; do
                if ! wait "$pid"; then failed=1; fi
            done
            pids=""
            active=0
        fi
    done
    for pid in $pids; do
        if ! wait "$pid"; then failed=1; fi
    done
    if [ "$failed" -ne 0 ]; then
        exit 1
    fi
}

cd "$proofs"
lean --version
bun --version

# Tier 0: root modules with no local imports (compiled to .olean for dependents)
run_tier \
    "PlaceOverlap:-o $scratch/PlaceOverlap.olean PlaceOverlap.lean" \
    "TypedDone:-o $scratch/TypedDone.olean TypedDone.lean" \
    "DecimalAtoms:-o $scratch/DecimalAtoms.olean DecimalAtoms.lean" \
    "NativeStorage:-o $scratch/NativeStorage.olean NativeStorage.lean" \
    "ChannelSafety:-o $scratch/ChannelSafety.olean ChannelSafety.lean" \
    "KernelRules:-o $scratch/KernelRules.olean KernelRules.lean"

# Tier 1: depend only on Tier 0
run_tier \
    "OwnershipFlow:-o $scratch/OwnershipFlow.olean OwnershipFlow.lean" \
    "MovedPlace:MovedPlace.lean" \
    "ProjectedStorage:ProjectedStorage.lean" \
    "DoneEncoding:DoneEncoding.lean" \
    "GoalStack:GoalStack.lean" \
    "KernelCheck:KernelCheck.lean"

# Tier 2: depend on OwnershipFlow
run_tier \
    "OwnershipWorklist:-o $scratch/OwnershipWorklist.olean OwnershipWorklist.lean" \
    "OwnershipLowering:-o $scratch/OwnershipLowering.olean OwnershipLowering.lean"

# Tier 3: unified S1 end-to-end composition
run_tier \
    "S1Composition:S1Composition.lean"

axiom_log="$scratch/axioms.log"
: > "$axiom_log"
for name in PlaceOverlap OwnershipFlow TypedDone DecimalAtoms MovedPlace OwnershipWorklist OwnershipLowering ProjectedStorage DoneEncoding GoalStack NativeStorage ChannelSafety S1Composition KernelRules KernelCheck; do
    cat "$scratch/out-$name.log"
    cat "$scratch/out-$name.log" >> "$axiom_log"
done

python3 - "$axiom_log" <<'PY'
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = 0
for match in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
    name = match.group(1)
    axioms = {item.strip() for item in match.group(2).split(",") if item.strip()}
    bad = axioms - allowed
    if bad:
        raise SystemExit(f"unexpected axioms for {name}: {sorted(bad)}")
    found += 1
no_axioms = len(re.findall(r"'[^']+' does not depend on any axioms", text))
total = found + no_axioms
if total == 0:
    raise SystemExit("no #print axioms lines were checked")
print(f"Verified {total} theorems use only a subset of [propext, Classical.choice, Quot.sound]")
PY

# Run Bend checks (in parallel up to PLEB_PROOF_JOBS)
bend_pids=""
bend_failed=0
active=0
for model in place-overlap moved-place ownership-flow projected-storage typed-done goal-stack kernel-rules; do
    (
        out="$scratch/bend-$model.log"
        if ! bun --no-env-file "$bend_root/bend2/main.ts" "$model.bend" --verdict > "$out" 2>&1; then
            echo "=== BEND FAILED: $model ===" >&2
            cat "$out" >&2
            exit 1
        fi
    ) &
    bend_pids="$bend_pids $!"
    active=$((active + 1))
    if [ "$active" -ge "$jobs" ]; then
        for pid in $bend_pids; do
            if ! wait "$pid"; then bend_failed=1; fi
        done
        bend_pids=""
        active=0
    fi
done
for pid in $bend_pids; do
    if ! wait "$pid"; then bend_failed=1; fi
done
if [ "$bend_failed" -ne 0 ]; then
    exit 1
fi
for model in place-overlap moved-place ownership-flow projected-storage typed-done goal-stack kernel-rules; do
    cat "$scratch/bend-$model.log"
done
