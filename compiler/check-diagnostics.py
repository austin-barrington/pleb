#!/usr/bin/env python3
"""Compare `check` diagnostics of a compiler with the seed's.

Every case of the conformance corpus (type, ownership, control-flow and
invalid-proof templates with their variants), plus each program in
compiler/diagnostic-tests/, is written to a scratch file and checked by
both compilers. A case is

  exact     when status, stdout and stderr all match;
  located   when status matches and the first diagnostic has the same file,
            line, column, code and underline width, but the text differs;
  passing   when the compiler meets the corpus expectation that
            check-conformance.py tests, whatever the seed prints;
  different otherwise.

The summary counts each kind per section. `--show N` prints the first N
differences of each section.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile
import importlib.util
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
CORPUS = HERE.parent / "tests" / "corpus"
EXTRA = HERE / "diagnostic-tests"
HEAD = re.compile(r"^(.*?):(\d+):(\d+): error (E\d{3}): ", re.MULTILINE)
UNDERLINE = re.compile(r"^[ \t]*\|[ \t]*(\^+)[ \t]*$", re.MULTILINE)

spec = importlib.util.spec_from_file_location("conformance", HERE / "check-conformance.py")
conformance = importlib.util.module_from_spec(spec)
spec.loader.exec_module(conformance)


def run(compiler, path):
    return subprocess.run(
        [str(compiler), "check", str(path)], env={}, capture_output=True,
        text=True, timeout=60, check=False,
    )


def location(result):
    head = HEAD.search(result.stderr)
    underline = UNDERLINE.search(result.stderr)
    return (
        head.groups() if head else None,
        len(underline.group(1)) if underline else None,
    )


def cases():
    sections = [
        ("types", "type-check.pleb.txt", range(10)),
        ("ownership", "ownership.pleb.txt", (None,)),
        ("control-flow", "control-flow.pleb.txt", (None,)),
        ("proofs", "invalid-proofs.pleb.txt", range(1, 6)),
    ]
    for label, filename, variants in sections:
        text = (CORPUS / filename).read_text(encoding="utf-8")
        for section in text.split("\n=== ")[1:]:
            header, template = section.split("\n", 1)
            expectation, name = header.split(" ", 1)
            template = template.removesuffix("\n")
            for variant in variants:
                source = template
                case = name
                if variant is not None:
                    source = source.replace("LONG", "9" * (4096 + variant)).replace("N", str(variant))
                    case = f"{name}, variant {variant}"
                yield label, case, source, expectation
    if EXTRA.is_dir():
        for path in sorted(EXTRA.glob("*.pleb")):
            yield "extra", path.name, path.read_text(encoding="utf-8"), None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("seed", type=Path)
    parser.add_argument("--show", type=int, default=0)
    parser.add_argument("--only", help="run only this section")
    options = parser.parse_args()
    compiler = options.compiler.resolve()
    seed = options.seed.resolve()
    counts = {}
    shown = {}
    with tempfile.TemporaryDirectory(prefix="pleb-diagnostics-") as temporary:
        scratch = Path(temporary) / "case.pleb"
        for label, case, source, expectation in cases():
            if options.only and label != options.only:
                continue
            scratch.write_text(source, encoding="utf-8")
            ours = run(compiler, scratch)
            theirs = run(seed, scratch)
            if (ours.returncode, ours.stdout, ours.stderr) == (theirs.returncode, theirs.stdout, theirs.stderr):
                kind = "exact"
            elif ours.returncode == theirs.returncode and location(ours) == location(theirs) and location(ours)[0]:
                kind = "located"
            else:
                kind = "different"
            passing = False
            if expectation == "ok":
                passing = ours.returncode == 0 and not ours.stdout and not ours.stderr
            elif expectation is not None:
                passing = conformance.matches_diagnostic(ours, expectation)
            tally = counts.setdefault(label, {"exact": 0, "located": 0, "different": 0, "passing": 0, "total": 0})
            tally[kind] += 1
            tally["total"] += 1
            tally["passing"] += passing
            if kind != "exact" and shown.get(label, 0) < options.show:
                shown[label] = shown.get(label, 0) + 1
                print(f"--- {label}: {case} ({kind})")
                print(f"seed  [{theirs.returncode}] {theirs.stderr.strip()[:600]}")
                print(f"ours  [{ours.returncode}] {ours.stderr.strip()[:600]}")
    for label, tally in counts.items():
        print(
            f"{label}: {tally['exact']} exact, {tally['located']} located, {tally['different']} different "
            f"of {tally['total']}; {tally['passing']} meet the conformance expectation"
        )


if __name__ == "__main__":
    main()
