#!/bin/sh
# Differential tests for the per-function backend (R10_NATIVE_CALLS.md, R10_ARM.md).
# Usage: check-calls.sh STAGE1 SEED [target] [test ...]
# Builds each compiler/calls-tests/NAME.pleb with STAGE1's target (defaulting to
# the host target: linux-aarch64 or linux-x86_64) and compares stdout, stderr
# and exit status with `SEED run`.
set -u
stage1=$1
seed=$2
shift 2
case "$(uname -m)" in
    aarch64) target=linux-aarch64 ;;
    *) target=linux-x86_64 ;;
esac
if [ $# -gt 0 ]; then
    case "$1" in
        linux-x86_64|linux-x86_64-calls|linux-aarch64|linux-aarch64-calls)
            target=$1
            shift
            ;;
    esac
fi
here=$(cd "$(dirname "$0")" && pwd)
tests_dir="$here/calls-tests"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ $# -eq 0 ]; then
    set -- $(cd "$tests_dir" && ls *.pleb | sed 's/\.pleb$//')
fi
pass=0
fail=0
for name in "$@"; do
    (cd "$tests_dir" && PLEB_PATH=. "$seed" run "$name.pleb" > "$work/$name.seed.out" 2> "$work/$name.seed.err"; echo $? > "$work/$name.seed.status")
    if ! (cd "$tests_dir" && "$stage1" "$target" "$name.pleb" "$work/$name" -l . > "$work/$name.build" 2>&1); then
        echo "BUILD-FAIL $name: $(head -c 300 "$work/$name.build")"
        fail=$((fail + 1))
        continue
    fi
    "$work/$name" > "$work/$name.native.out" 2> "$work/$name.native.err"
    echo $? > "$work/$name.native.status"
    if cmp -s "$work/$name.seed.out" "$work/$name.native.out" &&
            cmp -s "$work/$name.seed.err" "$work/$name.native.err" &&
            cmp -s "$work/$name.seed.status" "$work/$name.native.status"; then
        echo "PASS $name"
        pass=$((pass + 1))
    else
        echo "FAIL $name"
        diff "$work/$name.seed.out" "$work/$name.native.out" | head -10
        diff "$work/$name.seed.err" "$work/$name.native.err" | head -5
        echo "status seed $(cat "$work/$name.seed.status") native $(cat "$work/$name.native.status")"
        fail=$((fail + 1))
    fi
done
echo "passed $pass failed $fail"
[ "$fail" -eq 0 ]
