#!/bin/sh
set -eu

# Verify a single Linux RC executable and its .tar[.gz|.xz|.bz2] source archive.
# The archive needs compiler/main_linux.pleb and std/*.pleb, optionally beneath
# one release directory. Compiler and standard-library .pleb and pleb.toml
# files, plus an optional root pleb.toml, are the inputs to the rebuild.
# Set PLEB_RELEASE_EVIDENCE to an existing directory to retain logs and images.
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    printf 'usage: %s <release-executable> <source-archive> [linux-x86_64|linux-aarch64]\n' "$0" >&2
    exit 2
fi
if [ "$#" -eq 3 ]; then
    target=$3
else
    case "$(uname -m)" in
        aarch64) target=linux-aarch64 ;;
        *) target=linux-x86_64 ;;
    esac
fi
script_dir=$(CDPATH="" cd -- "$(dirname -- "$0")" && pwd -P)
. "$script_dir/native-host.sh"
native_host 2 "$target" '<release-executable>'
candidate=$(realpath -- "$1")
verify_native_image "$candidate"
if [ ! -f "$2" ]; then
    printf 'expected a source archive at %s\n' "$2" >&2
    exit 2
fi
unshare=$(command -v unshare)
python=$(command -v python3)
if [ -n "${PLEB_RELEASE_EVIDENCE:-}" ]; then
    evidence=$(CDPATH="" cd -- "$PLEB_RELEASE_EVIDENCE" && pwd -P)
    scratch=$(mktemp -d "$evidence/pleb-linux-release.XXXXXXXX")
else
    scratch=$(mktemp -d "${TMPDIR:-/tmp}/pleb-linux-release.XXXXXXXX")
    trap 'rm -rf -- "$scratch"' 0
fi
printf 'Linux release verification files: %s\n' "$scratch"
trap 'exit 1' HUP INT TERM

"$python" -IB - "$script_dir" "$scratch" "$unshare" "$python" "$candidate" "$2" "$target" <<'PY'
import hashlib
import importlib.util
import os
from pathlib import Path, PurePosixPath
import platform
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile

scripts, scratch = (Path(value).resolve() for value in sys.argv[1:3])
unshare, python, executable, source_archive, target = sys.argv[3:]
compiler_path = "/usr/local/bin/pleb"

spec = importlib.util.spec_from_file_location(
    "conformance", scripts / "check-conformance.py"
)
conformance = importlib.util.module_from_spec(spec)
spec.loader.exec_module(conformance)


def check_image(path):
    subprocess.run(
        [
            "/bin/sh", "-eu", "-c",
            '. "$1"; target="$3"; host=linux; verify_native_image "$2"',
            "verify-image", str(scripts / "native-host.sh"), str(path), target,
        ],
        check=True,
    )


def hash_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def extract_sources(archive, destination):
    with tarfile.open(archive, "r:*") as tar:
        files = {}
        for member in tar:
            path = PurePosixPath(member.name)
            if path.is_absolute() or ".." in path.parts:
                raise ValueError(f"unsafe archive path: {member.name}")
            if member.isdir():
                continue
            if not member.isfile() or path in files:
                raise ValueError(f"invalid or repeated archive member: {member.name}")
            files[path] = member

        entry = PurePosixPath("compiler/main_linux.pleb")
        prefixes = [path.parent.parent for path in files if path.parts[-2:] == entry.parts]
        if len(prefixes) != 1 or len(prefixes[0].parts) > 1:
            raise ValueError("expected one compiler/main_linux.pleb at the archive root or under a release directory")

        prefix = prefixes[0]
        inputs = []
        for path, member in sorted(files.items()):
            if not path.is_relative_to(prefix):
                continue
            relative = path.relative_to(prefix)
            if relative == PurePosixPath("pleb.toml") or (
                len(relative.parts) > 1
                and relative.parts[0] in ("compiler", "std")
                and (relative.suffix == ".pleb" or relative.name == "pleb.toml")
            ):
                output = destination / relative
                output.parent.mkdir(parents=True, exist_ok=True)
                with tar.extractfile(member) as source, output.open("xb") as target:
                    shutil.copyfileobj(source, target)
                output.chmod(0o644)
                inputs.append(relative)

        if not any(path.parts[0] == "std" and path.suffix == ".pleb" for path in inputs):
            raise ValueError("archive has no std/*.pleb inputs")
        return inputs


def jail(directory, image):
    directory.mkdir()
    (directory / "proc").mkdir()
    (directory / "tmp").mkdir(mode=0o700)
    installation = directory / compiler_path.lstrip("/")
    installation.parent.mkdir(parents=True)
    shutil.copyfile(image, installation)
    installation.chmod(0o755)
    check_image(installation)


# The launcher is loaded from the host before entering the chroot. No shell,
# interpreter, library dependencies, or toolchain are installed in the jail.
launcher = """
import ctypes, os, sys

PR_SET_SECUREBITS = 28
PR_SET_NO_NEW_PRIVS = 38
SECBIT_NOROOT = 1
SECBIT_NOROOT_LOCKED = 2

root, directory, executable, count = sys.argv[1:5]
count = int(count)
environment = dict(entry.split("=", 1) for entry in sys.argv[5:5 + count])
prctl = ctypes.CDLL(None, use_errno=True).prctl
os.chroot(root)
os.chdir(directory)
# The root mapping permits chroot. Prevent the candidate from regaining capabilities.
for option, value in ((PR_SET_SECUREBITS, SECBIT_NOROOT | SECBIT_NOROOT_LOCKED), (PR_SET_NO_NEW_PRIVS, 1)):
    if prctl(option, value, 0, 0, 0) != 0:
        raise OSError(os.strerror(ctypes.get_errno()))
os.execve(executable, [executable, *sys.argv[5 + count:]], environment)
"""


def isolated(directory, cwd, executable, arguments, environment=None, timeout=None):
    logs = Path(tempfile.mkdtemp(prefix="command.", dir=scratch))
    environment = [f"{key}={value}" for key, value in (environment or {}).items()]
    command = [
        unshare, "-Urnmfp", "--kill-child", f"--mount-proc={directory / 'proc'}",
        python, "-I", "-c", launcher, str(directory), cwd, executable,
        str(len(environment)), *environment, *arguments,
    ]
    (logs / "command").write_text(shlex.join(command) + "\n", encoding="utf-8")
    with (logs / "stdout").open("wb") as stdout, (logs / "stderr").open("wb") as stderr:
        result = subprocess.run(command, env={}, stdout=stdout, stderr=stderr, timeout=timeout)
    (logs / "status").write_text(f"{result.returncode}\n", encoding="utf-8")
    return subprocess.CompletedProcess(
        command,
        result.returncode,
        (logs / "stdout").read_text(encoding="utf-8"),
        (logs / "stderr").read_text(encoding="utf-8"),
    )


def require_success(result, description):
    if result.returncode or result.stdout or result.stderr:
        raise ValueError(
            f"{description}: expected status 0 with empty output, got {result.returncode}\n"
            f"{result.stdout}{result.stderr}"
        )


def check_installation(directory):
    project_root = directory / "projects"
    project_root.mkdir()

    def inside(path):
        return "/" + Path(path).relative_to(directory).as_posix()

    def run_tooling(requested, *arguments, cwd=None, env=None):
        if requested == installation:
            program = compiler_path
        else:
            check_image(requested)
            program = inside(requested)
        environment = {name: inside(value) for name, value in (env or {}).items()}
        return isolated(directory, inside(cwd or project_root), program, arguments, environment, 30)

    installation = directory / compiler_path.lstrip("/")
    conformance.run_compiler = run_tooling
    conformance.check_tooling(installation, project_root)
    library = run_tooling(project_root / "library", cwd=project_root)
    if (library.returncode, library.stdout, library.stderr) != (0, "42\n", ""):
        raise ValueError(f"library built with -l did not print the expected output\n{library.stdout}{library.stderr}")
    require_success(isolated(directory, "/", compiler_path, ["check", "--std"], timeout=30), "check --std")


def main():
    archive = scratch / "source-archive"
    shutil.copyfile(source_archive, archive)
    sources = scratch / "archive-sources"
    inputs = extract_sources(archive, sources)
    with (scratch / "sources.sha256").open("w", encoding="utf-8") as manifest:
        for path in inputs:
            manifest.write(f"{hash_file(sources / path)}  {path}\n")

    installed = scratch / "installed"
    jail(installed, executable)
    input_image = installed / compiler_path.lstrip("/")
    installed_hash = hash_file(input_image)
    provenance = scratch / "provenance"
    provenance.write_text(
        f"Host: {platform.platform()}\n"
        f"{hash_file(archive)}  source-archive\n"
        f"{installed_hash}  installed{compiler_path}\n",
        encoding="utf-8",
    )

    print("Checking public tooling and bundled standard library in the isolated installation", flush=True)
    check_installation(installed)
    if hash_file(input_image) != installed_hash:
        raise ValueError("the tooling checks changed the installed executable")

    successors = []
    for stage in ("successor", "rebuild"):
        directory = scratch / stage
        jail(directory, input_image)
        shutil.copytree(sources, directory / "source")
        print(f"Building {stage} from a fresh archive copy in an offline chroot", flush=True)
        require_success(
            isolated(directory, "/source", compiler_path, [
                "build", "compiler/main_linux.pleb", "-o", "/pleb",
            ]),
            stage,
        )
        input_image = directory / "pleb"
        check_image(input_image)
        with provenance.open("a", encoding="utf-8") as record:
            record.write(f"{hash_file(input_image)}  {stage}/pleb\n")
        successors.append(input_image)

    comparison = subprocess.run(["cmp", *(str(path) for path in successors)], check=False)
    if comparison.returncode == 1:
        raise ValueError("the two successor images differ")
    comparison.check_returncode()
    print("Verified the isolated installation and byte-identical offline successor builds", flush=True)


try:
    main()
except (OSError, ValueError, subprocess.SubprocessError, tarfile.TarError) as error:
    raise SystemExit(str(error)) from error
PY
