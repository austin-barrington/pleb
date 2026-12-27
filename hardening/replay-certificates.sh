#!/bin/sh
# Replay kernel certificates in Lean.
#
#   hardening/replay-certificates.sh DIR
#
# DIR holds the *.cert files written by hardening/emit-certificates.py. Every
# law in them must be replayed by hardening/proofs/KernelCheck.lean, whose
# checker is proved sound against the semantics in KernelRules.lean.
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 <certificate directory>" >&2
    exit 2
fi
certs=$(CDPATH="" cd -- "$1" && pwd -P)
proofs=$(CDPATH="" cd -- "$(dirname -- "$0")/proofs" && pwd -P)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pleb-certificates.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 1' HUP INT TERM

set -- "$certs"/*.cert
if [ ! -f "$1" ]; then
    echo "no certificates in $certs" >&2
    exit 1
fi
expected=$(cat "$@" | grep -c '^certificate law ' || true)
expected_names="$scratch/expected_laws.txt"
replayed_names="$scratch/replayed_laws.txt"
grep -h '^certificate law ' "$@" | awk '{print $3}' | sort > "$expected_names"

cd "$proofs"
lean --version
lean -j 1 -o "$scratch/KernelRules.olean" KernelRules.lean > "$scratch/rules.log" 2>&1 || {
    cat "$scratch/rules.log"
    exit 1
}
status=0
LEAN_PATH="$scratch" lean -j 1 --run KernelCheck.lean "$@" > "$scratch/replay.log" 2>&1 || status=$?
cat "$scratch/replay.log"
if [ "$status" -ne 0 ]; then
    echo "certificate replay failed" >&2
    exit 1
fi
# The checker's soundness theorem must rest on the standard axioms only.
grep -q "'KernelRules.checkLaws_sound' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
    "$scratch/replay.log"
replayed=$(sed -n 's/^\([0-9][0-9]*\) laws replayed, 0 certificates rejected$/\1/p' "$scratch/replay.log")
if [ "$replayed" != "$expected" ]; then
    echo "replayed ${replayed:-no} laws, expected $expected" >&2
    exit 1
fi
if grep -q '^ok ' "$scratch/replay.log"; then
    grep '^ok ' "$scratch/replay.log" | awk '{print $2}' | sort > "$replayed_names"
    if ! diff -u "$expected_names" "$replayed_names" > "$scratch/names.diff"; then
        echo "certificate law name mismatch:" >&2
        cat "$scratch/names.diff" >&2
        exit 1
    fi
fi
echo "Replayed all $expected laws in $# certificates"
