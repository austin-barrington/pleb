#!/bin/sh
# Install a prebuilt Pleb compiler release with SHA-256 verification.
#
#   curl -fsSL https://raw.githubusercontent.com/pleblang/pleb/main/install.sh | sh
#   PLEB_VERSION=v1.0.0-rc.1 sh install.sh
set -eu

REPO="${PLEB_REPO:-pleblang/pleb}"
VERSION="${PLEB_VERSION:-latest}"
INSTALL_DIR="${PLEB_INSTALL_DIR:-${HOME}/.local/bin}"

os="$(uname -s)"
arch="$(uname -m)"

case "$os" in
    Linux)  os_tag="linux" ;;
    Darwin) os_tag="macos" ;;
    *)
        echo "Unsupported OS: $os (for Windows, download pleb-windows-x86_64.zip from GitHub Releases)" >&2
        exit 1
        ;;
esac

case "$arch" in
    x86_64|amd64)  arch_tag="x86_64" ;;
    aarch64|arm64) arch_tag="aarch64" ;;
    *)
        echo "Unsupported architecture: $arch" >&2
        exit 1
        ;;
esac

archive="pleb-${os_tag}-${arch_tag}.tar.gz"
if [ "$VERSION" = "latest" ]; then
    base_url="https://github.com/${REPO}/releases/latest/download"
else
    base_url="https://github.com/${REPO}/releases/download/${VERSION}"
fi

tmp="$(mktemp -d "${TMPDIR:-/tmp}/pleb-install.XXXXXXXX")"
trap 'rm -rf -- "$tmp"' EXIT

echo "Downloading ${archive} from ${base_url}..."
curl -fsSL "${base_url}/${archive}" -o "${tmp}/${archive}"
curl -fsSL "${base_url}/SHA256SUMS" -o "${tmp}/SHA256SUMS"

expected="$(awk -v f="$archive" '$2 == f { print $1 }' "${tmp}/SHA256SUMS")"
if [ -z "$expected" ]; then
    echo "Could not find checksum for ${archive} in SHA256SUMS" >&2
    exit 1
fi

if command -v sha256sum >/dev/null 2>&1; then
    actual="$(sha256sum "${tmp}/${archive}" | awk '{ print $1 }')"
elif command -v shasum >/dev/null 2>&1; then
    actual="$(shasum -a 256 "${tmp}/${archive}" | awk '{ print $1 }')"
else
    echo "Neither sha256sum nor shasum found; cannot verify download" >&2
    exit 1
fi

if [ "$actual" != "$expected" ]; then
    echo "SHA-256 mismatch for ${archive}: expected ${expected}, got ${actual}" >&2
    exit 1
fi

tar -xzf "${tmp}/${archive}" -C "$tmp"
mkdir -p "$INSTALL_DIR"
mv "${tmp}/pleb" "${INSTALL_DIR}/pleb.new"
chmod +x "${INSTALL_DIR}/pleb.new"
mv "${INSTALL_DIR}/pleb.new" "${INSTALL_DIR}/pleb"

echo "Installed ${INSTALL_DIR}/pleb"
"${INSTALL_DIR}/pleb" --version
case ":${PATH}:" in
    *":${INSTALL_DIR}:"*) ;;
    *) echo "Add ${INSTALL_DIR} to your PATH to run 'pleb' directly." ;;
esac
