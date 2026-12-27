# Shared native host and executable checks.

native_host() {
    if [ "$1" -ne 2 ]; then
        printf 'usage: %s %s <linux-x86_64|linux-x86_64-calls|linux-aarch64|linux-aarch64-calls|macos-aarch64|macos-x86_64>\n' "$0" "$3" >&2
        exit 2
    fi
    target=$2
    system=$(uname -s)
    machine=$(uname -m)
    case "$target" in linux-*) host=linux ;; *) host=macos ;; esac
    case "$target:$system:$machine" in
        linux-x86_64:Linux:x86_64|linux-x86_64-calls:Linux:x86_64|linux-aarch64:Linux:aarch64|linux-aarch64-calls:Linux:aarch64|macos-aarch64:Darwin:arm64|macos-x86_64:Darwin:x86_64) ;;
        *) printf 'target %s requires its native host (found %s %s)\n' "$target" "$system" "$machine" >&2; exit 2 ;;
    esac
}

verify_native_image() {
    test -x "$1" || return 1
    if [ "$host" = linux ]; then
        header=$(LC_ALL=C readelf -hW "$1") || return 1
        segments=$(LC_ALL=C readelf -lW "$1") || return 1
        case "${target-}" in
            linux-aarch64*) expected_machine='AArch64'; expected_label='AArch64' ;;
            linux-x86_64*) expected_machine='Advanced Micro Devices X86-64'; expected_label='x86-64' ;;
            *)
                case "$(uname -m)" in
                    aarch64) expected_machine='AArch64'; expected_label='AArch64' ;;
                    *) expected_machine='Advanced Micro Devices X86-64'; expected_label='x86-64' ;;
                esac
                ;;
        esac
        if ! printf '%s\n' "$header" | grep -Eq 'Class:[[:space:]]+ELF64' ||
           ! printf '%s\n' "$header" | grep -Eq 'Type:[[:space:]]+EXEC' ||
           ! printf '%s\n' "$header" | grep -Eq "Machine:[[:space:]]+$expected_machine" ||
           printf '%s\n' "$segments" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
            printf 'expected a static %s ELF executable without a dynamic loader: %s\n' "$expected_label" "$1" >&2
            return 1
        fi
    else
        /usr/bin/codesign --verify "$1"
    fi
}

hash_image() {
    if [ "$host" = linux ]; then
        sha256sum "$1"
    else
        shasum -a 256 "$1"
    fi
}
