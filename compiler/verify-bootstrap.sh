#!/bin/sh
set -eu

script_dir=$(CDPATH="" cd -- "$(dirname -- "$0")" && pwd -P)
. "$script_dir/native-host.sh"
native_host "$#" "${2-}" '<stage1-executable>'

seed_dir=$(CDPATH="" cd -- "$(dirname -- "$1")" && pwd -P)
seed="$seed_dir/$(basename -- "$1")"
if [ ! -x "$seed" ]; then
    printf 'expected an executable Stage 1 compiler at %s\n' "$seed" >&2
    exit 2
fi
root=$(CDPATH="" cd -- "$(dirname -- "$0")/.." && pwd -P)
if [ -n "${PLEB_BOOTSTRAP_EVIDENCE:-}" ]; then
    evidence=$(CDPATH="" cd -- "$PLEB_BOOTSTRAP_EVIDENCE" && pwd -P)
    scratch=$(mktemp -d "$evidence/pleb-bootstrap.XXXXXXXX")
else
    scratch=$(mktemp -d "${TMPDIR:-/tmp}/pleb-bootstrap.XXXXXXXX")
    trap 'rm -rf -- "$scratch"' 0
fi
printf 'Bootstrap files: %s\n' "$scratch"
trap 'exit 1' HUP INT TERM

for stage in stage2 stage3; do
    mkdir -- "$scratch/$stage"
    if [ "$host" = linux ]; then
        # Each Linux root starts with only the compiler's Pleb inputs.
        (cd -- "$root" && find compiler std -type f \( -name '*.pleb' -o -name pleb.toml \) \
            -exec cp --parents -t "$scratch/$stage" -- {} +)
    else
        cp -R -- "$root/compiler" "$root/std" "$scratch/$stage/"
    fi
done

linux_isolated() (
    directory=$1
    shift
    unshare=$(command -v unshare)
    chroot=$(command -v chroot)
    /usr/bin/env -i "$unshare" -Urnmfp --kill-child --mount-proc="$directory/proc" \
        "$chroot" "$directory" "$@"
)

build() (
    if [ "$host" = linux ]; then
        cp -- "$1" "$2/input-compiler"
        mkdir "$2/proc"
        if [ "$1" = "$seed" ]; then
            # Stage 1 is linked by Rust. Stage 2 is checked for dynamic
            # dependencies before it can run in the second source copy.
            ldd "$1" > "$scratch/stage1.ldd"
            awk '$2 == "=>" && $3 == "not" { exit 1 }
                 $2 == "=>" && $3 ~ /^\// { print $3 }
                 $1 ~ /^\// { print $1 }' "$scratch/stage1.ldd" > "$scratch/stage1.libraries"
            while IFS= read -r library; do
                mkdir -p "$2$(dirname -- "$library")"
                cp -L -- "$library" "$2$library"
            done < "$scratch/stage1.libraries"
        fi
        printf 'Isolating %s with unshare -Urnmfp and chroot\n' "$2"
        linux_isolated "$2" /input-compiler "$target" compiler/main_linux.pleb pleb
    else
        cd -- "$2"
        /usr/bin/env -i "$1" "$target" compiler/main.pleb pleb
    fi
)

if [ -n "${PLEB_BOOTSTRAP_EVIDENCE:-}" ]; then
    {
        printf 'Target: %s\n' "$target"
        uname -srm
        if command -v git >/dev/null 2>&1 &&
                git -C "$root" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
            printf 'Source revision: '
            git -C "$root" rev-parse HEAD
        fi
        printf 'Stage 1 SHA-256: '
        hash_image "$seed"
    } > "$scratch/provenance"

    record_sources() (
        cd -- "$scratch/$1"
        if [ "$host" = linux ]; then
            find compiler std -type f -exec sha256sum -- {} +
        else
            find compiler std -type f -exec shasum -a 256 -- {} +
        fi > "$scratch/$1.sources.unsorted"
        LC_ALL=C sort "$scratch/$1.sources.unsorted" > "$scratch/$1.sources"
        rm -- "$scratch/$1.sources.unsorted"
    )
    record_sources stage2
    record_sources stage3
    cmp "$scratch/stage2.sources" "$scratch/stage3.sources"
fi

printf 'Building Stage 2 for %s\n' "$target"
build "$seed" "$scratch/stage2"
verify_native_image "$scratch/stage2/pleb"
hash_image "$scratch/stage2/pleb"
printf 'Building Stage 3 for %s\n' "$target"
build "$scratch/stage2/pleb" "$scratch/stage3"
verify_native_image "$scratch/stage3/pleb"
hash_image "$scratch/stage3/pleb"
cmp "$scratch/stage2/pleb" "$scratch/stage3/pleb"

mkdir "$scratch/local"
printf 'func text() str { return "Pleb bootstrap" }\n' > "$scratch/local/greeting.pleb"
printf 'import std/io\nimport local / greeting\nfunc main() err { return io::print(greeting::text()) }\n' > "$scratch/smoke.pleb"
printf 'func main() err { return 42 }\n' > "$scratch/invalid.pleb"
printf 'Pleb bootstrap\n' > "$scratch/expected"
for stage in stage2 stage3; do
    directory="$scratch/$stage"
    compiler="$directory/pleb"
    invalid_status=0
    if [ "$host" = linux ]; then
        # Use the generated compiler with source inputs and the kernel only.
        smoke_root="$directory/smoke-root"
        mkdir -p "$smoke_root/proc"
        cp -- "$compiler" "$scratch/smoke.pleb" "$scratch/invalid.pleb" "$smoke_root/"
        cp -R -- "$scratch/local" "$smoke_root/"
        linux_isolated "$smoke_root" /pleb "$target" /smoke.pleb /smoke
        verify_native_image "$smoke_root/smoke"
        mv -- "$smoke_root/smoke" "$directory/smoke"
        run_root="$directory/run-root"
        mkdir -p "$run_root/proc"
        cp -- "$directory/smoke" "$run_root/smoke"
        linux_isolated "$run_root" /smoke > "$directory/stdout" 2> "$directory/stderr"
        linux_isolated "$smoke_root" /pleb "$target" /invalid.pleb /invalid \
            > "$directory/invalid.stdout" 2> "$directory/invalid.stderr" || invalid_status=$?
        test ! -e "$smoke_root/invalid"
    else
        /usr/bin/env -i "$compiler" "$target" "$scratch/smoke.pleb" "$directory/smoke"
        verify_native_image "$directory/smoke"
        /usr/bin/env -i "$directory/smoke" > "$directory/stdout" 2> "$directory/stderr"
        /usr/bin/env -i "$compiler" "$target" "$scratch/invalid.pleb" "$directory/invalid" \
            > "$directory/invalid.stdout" 2> "$directory/invalid.stderr" || invalid_status=$?
        test ! -e "$directory/invalid"
    fi
    cmp "$scratch/expected" "$directory/stdout"
    test ! -s "$directory/stderr"
    if [ "$invalid_status" -ne 1 ]; then
        printf '%s returned status %s for invalid input (expected 1)\n' "$stage" "$invalid_status" >&2
        exit 1
    fi
    test ! -s "$directory/invalid.stdout"
    if [ "$host" = linux ]; then
        printf '%s\n' '/invalid.pleb:1:26: error E006: return is missing an err value' '   |' \
            ' 1 | func main() err { return 42 }' '   |                          ^^' \
            '   = supply the declared return values ending in noerr or error' | cmp - "$directory/invalid.stderr"
    else
        test -s "$directory/invalid.stderr"
    fi
    printf '%s passed smoke and invalid-input checks\n' "$stage"
done
cmp "$scratch/stage2/smoke" "$scratch/stage3/smoke"
cmp "$scratch/stage2/invalid.stdout" "$scratch/stage3/invalid.stdout"
cmp "$scratch/stage2/invalid.stderr" "$scratch/stage3/invalid.stderr"

mkdir "$scratch/corpus"
awk -v dir="$scratch/corpus" '
    /^=== / {
        if (file != "") close(file)
        file = sprintf("%s/%03d.pleb", dir, ++count)
        next
    }
    file != "" { print > file }
    END { if (count != 100) exit 1 }
' "$root/tests/corpus/bootstrap.pleb.txt"
printf 'Checking token and AST parity on the 100-case bootstrap corpus\n'
for source in "$scratch/corpus/"*.pleb; do
    for command in tokens ast; do
        /usr/bin/env -i "$seed" "$command" "$source" > "$scratch/reference"
        for stage in stage2 stage3; do
            /usr/bin/env -i "$scratch/$stage/pleb" "$command" "$source" > "$scratch/actual"
            if ! cmp "$scratch/reference" "$scratch/actual"; then
                printf '%s %s differed on %s\n' "$stage" "$command" "$source" >&2
                exit 1
            fi
        done
    done
done
if [ "$host" = linux ]; then
    # Linux x86-64 uses the per-function backend. The native suite checks its
    # programs' output, and the differential ladder compares them with the
    # Rust seed, which it needs.
    for stage in stage2 stage3; do
        printf 'Running the native regression suite with %s\n' "$stage"
        "$root/compiler/check-native.sh" "$scratch/$stage/pleb" "$target"
    done
    if [ -n "${PLEB_SEED:-}" ]; then
        for stage in stage2 stage3; do
            printf 'Running the native differential ladder with %s\n' "$stage"
            python3 "$root/compiler/check-native-ladder.py" "$scratch/$stage/pleb" "$PLEB_SEED" "$target"
        done
    else
        printf 'Skipped the native differential ladder: set PLEB_SEED to the Rust seed\n'
    fi
    for stage in stage2 stage3; do
        printf 'Running portable conformance with %s\n' "$stage"
        python3 "$root/compiler/check-conformance.py" "$scratch/$stage/pleb"
    done
    printf 'Verified reproducible self-build, smoke and invalid-input checks, corpus parity, native regressions and portable conformance for %s\n' "$target"
    exit 0
fi
for stage in stage2 stage3; do
    printf 'Running the native regression suite with %s\n' "$stage"
    "$root/compiler/check-native.sh" "$scratch/$stage/pleb" "$target"
done
printf 'Verified reproducible self-build, corpus parity, and native regressions for %s\n' "$target"
