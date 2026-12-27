#!/usr/bin/env python3
"""Write a kernel certificate for every law the conformance suite accepts.

    hardening/emit-certificates.py COMPILER OUT

Each standard-library module with laws, and each section of the bootstrap
corpora that declares one, is checked with `check --certificates`. The check
must pass and its certificate must hold one law record per `law` in the
source; it is written to OUT/NAME.cert for hardening/replay-certificates.sh.

The invalid proofs of tests/corpus/invalid-proofs.pleb.txt, materialized as
check-conformance.py does, must each be rejected with no certificate.
"""
import argparse
import importlib.util
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "tests" / "corpus"
LAW = re.compile(rb"^law\s+([A-Za-z_][A-Za-z0-9_]*)\b", re.MULTILINE)
CERT_LAW = re.compile(rb"^certificate law (\S+)\s", re.MULTILINE)


def load_valid_proof_modules():
    spec = importlib.util.spec_from_file_location(
        "conformance", ROOT / "compiler" / "check-conformance.py"
    )
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.VALID_PROOF_MODULES


def native_suite_law_sources():
    script = (ROOT / "compiler" / "check-native.sh").read_text(encoding="utf-8")
    rejects = set(re.findall(r"reject_check\s+([A-Za-z0-9_-]+)", script))
    for match in re.finditer(r"for name in ([^;]+);\s*do\s*\n?\s*reject_check", script):
        for word in match.group(1).split():
            rejects.add(word)
    lines = script.splitlines()
    opener = re.compile(r'cat > "\$scratch/([^"]+)" <<\'PLEB\'')
    found = []
    index = 0
    while index < len(lines):
        match = opener.search(lines[index])
        if not match:
            index += 1
            continue
        name = match.group(1)
        body = []
        index += 1
        while lines[index] != "PLEB":
            body.append(lines[index])
            index += 1
        index += 1
        text = ("\n".join(body) + "\n").encode("utf-8")
        stem = name.removesuffix(".pleb")
        if LAW.search(text) and stem not in rejects and not stem.startswith("reject-"):
            slug = re.sub(r"[^a-z0-9]+", "-", stem.lower()).strip("-")
            found.append((f"native-{slug}", text))
    return found


def check(compiler, source):
    return subprocess.run(
        [str(compiler), "check", "--certificates", str(source)],
        env={},
        capture_output=True,
        timeout=120,
        check=False,
    )


def check_std_module(compiler, mod_name):
    return subprocess.run(
        [str(compiler), "check", "--certificates", "--std-module", mod_name],
        env={},
        capture_output=True,
        timeout=120,
        check=False,
    )


def sections(name):
    return (CORPUS / name).read_bytes().split(b"\n=== ")[1:]


def emit(compiler, out, scratch):
    sources = []
    for module in sorted((ROOT / "std").rglob("*.pleb")):
        text = module.read_bytes()
        if LAW.search(text):
            rel = module.relative_to(ROOT / "std").with_suffix("").as_posix()
            rel_stem = rel.replace("/", "-")
            std_name = "std" if rel == "prelude" else f"std/{rel}"
            sources.append((f"std-{rel_stem}", text, std_name))
    for corpus in ("bootstrap.pleb.txt", "bootstrap-formatted.pleb.txt"):
        for index, section in enumerate(sections(corpus)):
            header, text = section.split(b"\n", 1)
            if LAW.search(text):
                slug = re.sub(rb"[^a-z0-9]+", b"-", header.lower()).decode().strip("-")
                sources.append((f"{corpus.split('.')[0]}-{index:03d}-{slug}", text, None))
    for name, text in load_valid_proof_modules():
        sources.append((f"proof-{name}", text.encode("utf-8"), None))
    for name, text in native_suite_law_sources():
        sources.append((name, text, None))
    for extra_path in sorted((ROOT / "hardening").glob("*_laws.pleb")):
        text = extra_path.read_bytes()
        if LAW.search(text):
            sources.append((f"hardening-{extra_path.stem}", text, None))
    for ex_path in sorted((ROOT / "examples").rglob("*.pleb")) if (ROOT / "examples").is_dir() else []:
        text = ex_path.read_bytes()
        if LAW.search(text):
            rel = ex_path.relative_to(ROOT / "examples").with_suffix("").as_posix().replace("/", "-")
            sources.append((f"example-{rel}", text, None))
    total = 0
    for name, text, std_mod in sources:
        if std_mod is not None:
            result = check_std_module(compiler, std_mod)
        else:
            source = scratch / "laws.pleb"
            source.write_bytes(text)
            result = check(compiler, source)
        expected_names = [m.decode("utf-8") for m in LAW.findall(text)]
        actual_names = [m.decode("utf-8") for m in CERT_LAW.findall(result.stdout)]
        if (
            result.returncode != 0
            or result.stderr
            or len(actual_names) != len(expected_names)
            or sorted(actual_names) != sorted(expected_names)
        ):
            raise ValueError(
                f"{name}: expected certified laws {expected_names!r}, got status {result.returncode} "
                f"and laws {actual_names!r}\n{result.stderr.decode(errors='replace')}"
            )
        (out / f"{name}.cert").write_bytes(result.stdout)
        total += len(expected_names)
    return len(sources), total


def rejected(compiler, scratch):
    count = 0
    for section in sections("invalid-proofs.pleb.txt"):
        header, template = section.split(b"\n", 1)
        template = template.removesuffix(b"\n")
        for variant in range(1, 6):
            text = template.replace(b"LONG", b"9" * (4096 + variant)).replace(b"N", str(variant).encode())
            source = scratch / "invalid.pleb"
            source.write_bytes(text)
            result = check(compiler, source)
            if result.returncode == 0 or b"certificate" in result.stdout:
                raise ValueError(
                    f"invalid proof {header.decode()}, variant {variant}: "
                    f"status {result.returncode}, certificate output {len(result.stdout)} bytes"
                )
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("out", type=Path)
    arguments = parser.parse_args()
    compiler = arguments.compiler.resolve()
    arguments.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="pleb-certificates-") as temporary:
        scratch = Path(temporary)
        modules, laws = emit(compiler, arguments.out, scratch)
        invalid = rejected(compiler, scratch)
    print(f"Certified {laws} laws in {modules} modules; {invalid} invalid proofs rejected without one")


if __name__ == "__main__":
    main()
