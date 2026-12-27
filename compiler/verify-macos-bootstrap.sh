#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    printf 'usage: %s <stage1-executable> <macos-aarch64|macos-x86_64>\n' "$0" >&2
    exit 2
fi
case "$2" in
    macos-aarch64|macos-x86_64) ;;
    *) printf 'unknown macOS target %s\n' "$2" >&2; exit 2 ;;
esac

script_dir=$(CDPATH="" cd -- "$(dirname -- "$0")" && pwd -P)
exec "$script_dir/verify-bootstrap.sh" "$@"
