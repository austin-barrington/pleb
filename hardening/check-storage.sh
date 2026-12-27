#!/bin/sh
# Build the checking compiler (see "Storage refinement" in README.md) with a
# Stage 2, have it rebuild itself to a fixed point, and run portable
# conformance and the native suite with it.
set -eu

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo "usage: $0 <Stage 2 compiler> [linux-x86_64|linux-aarch64]" >&2
    exit 2
fi
stage2=$(CDPATH="" cd -- "$(dirname -- "$1")" && pwd -P)/$(basename -- "$1")
repo=$(CDPATH="" cd -- "$(dirname -- "$0")/.." && pwd -P)
if [ "$#" -eq 2 ]; then
    target=$2
else
    case "$(uname -m)" in
        aarch64) target=linux-aarch64 ;;
        *) target=linux-x86_64 ;;
    esac
fi
. "$repo/compiler/native-host.sh"
native_host 2 "$target" '<Stage 2 compiler>'
work=$(mktemp -d "${TMPDIR:-/tmp}/pleb-storage.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 1' HUP INT TERM

mkdir -p "$work/src"
cp -R "$repo/compiler" "$repo/std" "$work/src/"
for file in "$work/src/compiler/ir.pleb" "$work/src/compiler/emit.pleb" "$work/src/compiler/emit_a64.pleb"; do
    sed 's/^const checked_storage = 0$/const checked_storage = 1/' "$file" > "$file.checked"
    if cmp -s "$file" "$file.checked"; then
        echo "$file: no checked_storage constant to set" >&2
        exit 1
    fi
    mv "$file.checked" "$file"
done

cd "$work/src"
# Stage 2 builds a compiler that emits checked programs; that compiler
# builds itself, so the result also runs checked.
/usr/bin/env -i "$stage2" "$target" compiler/main_linux.pleb "$work/pleb-emits-checked"
/usr/bin/env -i "$work/pleb-emits-checked" "$target" compiler/main_linux.pleb "$work/pleb-checked"
/usr/bin/env -i "$work/pleb-checked" "$target" compiler/main_linux.pleb "$work/pleb-checked-again"
cmp "$work/pleb-checked" "$work/pleb-checked-again"
sha256sum "$work/pleb-checked" "$work/pleb-checked-again"
echo "The checked compiler rebuilds itself byte for byte."

cd "$repo"
python3 compiler/check-conformance.py "$work/pleb-checked"
sh compiler/check-native.sh "$work/pleb-checked" "$target"
