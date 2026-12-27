#!/usr/bin/env python3
"""Complete error-code matrix, linter warning, and S4 OS-error suite (Track 9A/9B).

Verifies:
  1. Every one of the 41 active `Ennn` codes emitted by `compiler/` has:
       - >= 2 distinct negative fixtures (status != 0, `file:line:col: error Ennn:`,
         caret underline `^`, and non-empty `= ` suggestion line), and
       - >= 1 valid fixed counterpart passing `pleb check` (status 0, empty stdout/stderr).
  2. All 5 linter warnings (`W101`-`W105`) fire under `pleb check --lint`
     (status 0, `file:line:col: warning W10x:`, caret underline, `= ` suggestion),
     stay silent under default `pleb check`, and do not fire on a clean counterpart.
  3. S4 runtime `err` propagation:
       - ENOENT (`io::read_file`, `io::rename` on missing path)
       - EEXIST (`io::create_bytes`, `io::create_dir` on existing path)
       - EACCES (`io::read_file` on chmod 0000 file when non-root)
       - atomic `io::rename` overwriting existing target with exact new content
       - `process::run` / `process::output` returning non-zero child exit status cleanly

Usage:
  python3 compiler/check-errors-matrix.py /path/to/pleb
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
CORPUS = ROOT / "tests" / "corpus"
DIAG_TESTS = ROOT / "compiler" / "diagnostic-tests"

ACTIVE_CODES = (
    # E3xx
    "E301", "E302", "E304", "E305", "E306",
    # E0xx
    "E001", "E002", "E003", "E004", "E005", "E006", "E007", "E008", "E009", "E010",
    "E012", "E013", "E014", "E030", "E031", "E032", "E033", "E034", "E035", "E037",
    "E038", "E039", "E041",
    # E1xx
    "E101", "E104", "E105", "E106",
    # E2xx
    "E201", "E202", "E203", "E204", "E205", "E206", "E207", "E208", "E209",
)

DIAG_RE = re.compile(r"^.+?:\d+:\d+: (error|warning) ([EW]\d{3}): .+", re.MULTILINE)
CARET_RE = re.compile(r"^\s*\|\s*\^+\s*$", re.MULTILINE)
SUGG_RE = re.compile(r"^\s*=\s+\S.+$", re.MULTILINE)

# Supplement codes with <2 corpus triggers so every active code has >=2 negative tests.
EXTRA_NEGATIVES = {
    "E301": [
        ('func main() err {\n    s := "unterminated\n    return noerr\n}\n'),
        ('func f() str { return "abc }\n'),
    ],
    "E304": [
        ("struct Pair { a: int, a: int, }\n"),
        ("choice Kind { one, one, }\n"),
    ],
    "E305": [
        ("func f() int { return 1e }\n"),
        ("func f() int { return 0x }\n"),
    ],
    "E306": [
        ("func f() {\n\treturn\n}\n"),
        ("func f(x: int) {}\nfunc g() { f (1) }\n"),
    ],
    "E003": [
        ("func f(flag: bool) int {\n    if flag { return 1 }\n}\n"),
    ],
    "E007": [
        ("import std/no_such_module\nfunc main() err { return noerr }\n"),
    ],
    "E009": [
        ("func f() int { return [10, 20][2] }\n"),
    ],
    "E012": [
        ("func f() int {\n    p := (1, 2)\n    return p.3\n}\n"),
    ],
    "E014": [
        ("func f(a: int, b: int) int { return a / b }\n"),
        ("func f(a: int, b: int) int { return a % b }\n"),
    ],
    "E030": [
        ('func take(s: str) {}\nfunc inspect(s: &str) {}\nfunc f() {\n    x := "hi"\n    take(x)\n    inspect(&x)\n}\n'),
    ],
    "E035": [
        ('func inspect(s: &str) {}\nfunc f() { inspect(&("a" + "b")) }\n'),
    ],
    "E037": [
        ("import std/sync\nfunc f() err {\n    ch := sync::channel<int>(2)\n    e1 := ch.close()\n    if e1 != noerr { return e1 }\n    return ch.send(1)\n}\n"),
        ("import std/sync\nfunc f() err {\n    ch := sync::channel<int>(1)\n    e1 := ch.close()\n    if e1 != noerr { return e1 }\n    e2 := ch.send(42)\n    return e2\n}\n"),
    ],
    "E039": [
        ('struct Box { name: str, }\nfunc f(b: &Box) str { return b.name }\n'),
    ],
    "E101": [
        ("func f() int {\n    return 1\n    x := 2\n    return x\n}\n"),
    ],
    "E105": [
        ("func f(flag: bool) int {\n    x := if flag { 1 }\n    return x\n}\n"),
    ],
    "E201": [
        ("law bad2 { for x: int: x == x }\nproof {\n    induct x {\n        case zero { done }\n        case positive(n) { ih(n + 2) }\n        case negative(n) { done }\n    }\n}\n"),
    ],
    "E202": [
        ("law bad2 { 1 == 1 }\nproof { missing_fn(1) == 1 }\n"),
    ],
    "E203": [
        ("law large2 { " + ("9" * 4098) + " == " + ("9" * 4098) + " }\nproof { done }\n"),
    ],
    "E204": [
        ("law open2 { for b: bool: b == b }\nproof {\n    cases b {\n        case true { done }\n    }\n}\n"),
    ],
    "E205": [
        ("law bad2 { 2 + 2 == 5 }\nproof { done }\n"),
    ],
    "E206": [
        ("const k = 0\nchoice Box { box(int), }\nfunc unbox(b: Box) int { return case b { box(v) => v, } }\nlaw shadow { for b: Box: unbox(b) == k }\nproof {\n    cases b {\n        case box(k) { done }\n    }\n}\n"),
    ],
    "E207": [
        ("law c1 { for n: int: n == n }\nproof { c2(n) }\nlaw c2 { for n: int: n == n }\nproof { c1(n) }\n"),
    ],
    "E208": [
        ("law partial2 { for x: int: x % 0 == 0 }\nproof { done }\n"),
    ],
}

# One valid fixed counterpart for every active code.
FIXED_COUNTERPARTS = {
    "E301": 'func main() err {\n    s := "closed"\n    return noerr\n}\n',
    "E302": "func main() err { return noerr }\n",
    "E304": "struct Pair { a: int, b: int, }\n",
    "E305": "func f() int { return 0x10 }\n",
    "E306": "func f(x: int) {}\nfunc g() { f(1) }\n",
    "E001": "func f() int { return 42 }\n",
    "E002": "func f() int {\n    x := 1\n    return x\n}\n",
    "E003": "func f(flag: bool) int {\n    if flag { return 1 }\n    return 0\n}\n",
    "E004": "func f() (int, err) { return 1, noerr }\n",
    "E005": "func step() err { return noerr }\nfunc main() err {\n    e := step()\n    return e\n}\n",
    "E006": "func f() err { return noerr }\n",
    "E007": "import std/io\nfunc main() err { return io::print(\"ok\") }\n",
    "E008": "struct User { age: int, }\nfunc f(u: User) int { return u.age }\n",
    "E009": "func f() int {\n    xs := [10, 20]\n    return xs[1]\n}\n",
    "E010": 'func f(s: str) int { return s.len() }\n',
    "E012": "func f() int {\n    p := (1, 2)\n    return p.1\n}\n",
    "E013": "choice Shape { circle(int), }\nfunc f() Shape { return Shape.circle(1) }\n",
    "E014": "func f(a: int, b: int) int {\n    if b == 0 { return 0 }\n    return a / b\n}\n",
    "E030": 'func take(s: str) {}\nfunc inspect(s: &str) {}\nfunc f() {\n    x := "hi"\n    inspect(&x)\n    take(x)\n}\n',
    "E031": "struct Pair { a: int, b: int, }\nfunc touch(x: &mut int, y: &mut int) {}\nfunc f() {\n    p := Pair{ a: 1, b: 2 }\n    touch(&mut p.a, &mut p.b)\n}\n",
    "E032": "func read(x: &int) {}\nfunc f() {\n    x := 1\n    r := &x\n    read(r)\n    x = 2\n}\n",
    "E033": "struct Owned { field: int, }\n",
    "E034": "func keep(x: &int) int { return x.clone() }\n",
    "E035": 'func inspect(s: &str) {}\nfunc f() {\n    tmp := "a" + "b"\n    inspect(&tmp)\n}\n',
    "E037": "import std/sync\nfunc f() err {\n    ch := sync::channel<int>(2)\n    e := ch.send(1)\n    if e != noerr { return e }\n    return ch.close()\n}\n",
    "E038": 'func take(s: str) {}\nfunc f() {\n    x := "hi"\n    y := x.clone()\n    take(x)\n    take(y)\n}\n',
    "E039": 'struct Box { name: str, }\nfunc f(b: &Box) str { return b.name.clone() }\n',
    "E041": "struct Pair { left: int, }\nfunc f(x: &mut Pair) { x.left = 4 }\n",
    "E101": "func f() int { return 1 }\n",
    "E104": "func f() {\n    for {\n        break\n    }\n}\n",
    "E105": "func f(flag: bool) int {\n    return if flag { 1 } else { 0 }\n}\n",
    "E106": "func f() int { return 1 }\n",
    "E201": "law ok_ind { for x: int: x == x }\nproof {\n    induct x {\n        case zero { done }\n        case positive(n) { ih(n) }\n        case negative(n) { done }\n    }\n}\n",
    "E202": "func id(x: int) int { return x }\nlaw ok_id { id(1) == 1 }\nproof { done }\n",
    "E203": "law ok_small { 9 == 9 }\nproof { done }\n",
    "E204": "law ok_closed { 1 == 1 }\nproof { done }\n",
    "E205": "law ok_eq { 2 + 2 == 4 }\nproof { done }\n",
    "E206": "law ok_lem { for x: int: x == x }\nproof { done }\nlaw ok_use { 1 == 1 }\nproof { ok_lem(1) }\n",
    "E207": "law ok_base { for n: int: n == n }\nproof { done }\n",
    "E208": "law ok_div { 4 / 2 == 2 }\nproof { done }\n",
    "E209": "func pure_fn() int { return 1 }\nlaw ok_pure { pure_fn() == 1 }\nproof { done }\n",
}

S4_OS_PROGRAM = """import std/io
import std/process

func main() err {
    args, aerr := process::args()
    if aerr != noerr { return aerr }
    if args.len() != 1 { return error("expected scratch dir arg") }
    dir := args[0].clone()

    # ENOENT on read_file
    missing_text, e1 := io::read_file(dir.clone() + "/missing.txt")
    if e1 == noerr { return error("expected ENOENT from read_file") }
    if missing_text != "" { return error("unexpected text on ENOENT") }

    # ENOENT on rename
    e2 := io::rename(dir.clone() + "/missing-src", dir.clone() + "/missing-dst")
    if e2 == noerr { return error("expected ENOENT from rename") }

    # Atomic rename overwrite + exact content check
    src := dir.clone() + "/src.txt"
    dst := dir.clone() + "/dst.txt"
    e3 := io::write_file(src.clone(), "new-content")
    if e3 != noerr { return e3 }
    e4 := io::write_file(dst.clone(), "old-content")
    if e4 != noerr { return e4 }
    e5 := io::rename(src, dst.clone())
    if e5 != noerr { return e5 }
    got, e6 := io::read_file(dst.clone())
    if e6 != noerr { return e6 }
    if got != "new-content" { return error("rename overwrite mismatch: %s", got) }

    # EEXIST on create_bytes and create_dir
    e7 := io::create_bytes(dst, [0x41])
    if e7 == noerr { return error("expected EEXIST from create_bytes") }
    sub := dir.clone() + "/sub"
    e8 := io::create_dir(sub.clone())
    if e8 != noerr { return e8 }
    e9 := io::create_dir(sub)
    if e9 == noerr { return error("expected EEXIST from create_dir") }

    # Child non-zero exit status propagates cleanly without crashing
    code, e10 := process::run("/bin/sh", ["-c", "exit 7"])
    if e10 != noerr { return e10 }
    if code != 7 { return error("expected exit 7, got %d", code) }

    status, out, stderr_text, e11 := process::output("/bin/sh", ["-c", "echo hi; exit 3"])
    if e11 != noerr { return e11 }
    if status != 3 || !out.starts_with("hi") || stderr_text != "" {
        return error("unexpected process::output status=%d out=%s", status, out)
    }

    return io::print("S4_OK")
}
"""


def run_cmd(cmd, timeout=60):
    return subprocess.run(
        [str(c) for c in cmd],
        env={"PATH": f"{Path.home() / '.local' / 'bin'}:/usr/local/bin:/usr/bin:/bin"},
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def harvest_corpus():
    found = {c: [] for c in ACTIVE_CODES}
    for fname in ("type-check.pleb.txt", "ownership.pleb.txt", "control-flow.pleb.txt", "invalid-proofs.pleb.txt"):
        text = (CORPUS / fname).read_text(encoding="utf-8")
        for section in text.split("\n=== ")[1:]:
            header, template = section.split("\n", 1)
            tok = header.split(" ", 1)[0]
            code = tok.split("@", 1)[0]
            if code in found:
                src = template.replace("LONG", "9" * 4097).replace("N", "1")
                found[code].append((f"{fname}:{header[:40]}", src))
    return found


def assert_diag(res, expected_code, label, kind="error"):
    if kind == "error" and res.returncode == 0:
        raise AssertionError(f"[{label}] expected non-zero exit for {expected_code}, got 0")
    if kind == "warning" and res.returncode != 0:
        raise AssertionError(f"[{label}] expected exit 0 for warning {expected_code}, got {res.returncode}: {res.stderr}")
    matches = [(m.group(1), m.group(2)) for m in DIAG_RE.finditer(res.stderr)]
    if (kind, expected_code) not in matches:
        raise AssertionError(f"[{label}] expected {kind} {expected_code} with file:line:col, got:\n{res.stderr}")
    if not CARET_RE.search(res.stderr):
        raise AssertionError(f"[{label}] missing caret underline in:\n{res.stderr}")
    if not SUGG_RE.search(res.stderr):
        raise AssertionError(f"[{label}] missing concrete `= ` suggestion in:\n{res.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    compiler = args.compiler.resolve()

    corpus = harvest_corpus()
    with tempfile.TemporaryDirectory(prefix="pleb-err-matrix-") as tmp_str:
        tmp = Path(tmp_str)
        neg_total = 0
        fix_total = 0

        failures = []
        for code in ACTIVE_CODES:
            fixtures = list(corpus[code])[:2]
            for i, extra in enumerate(EXTRA_NEGATIVES.get(code, [])):
                if len(fixtures) >= 2:
                    break
                fixtures.append((f"inline-{code}-{i}", extra))
            if len(fixtures) < 2:
                failures.append(f"{code}: only {len(fixtures)} negative fixture(s); need >= 2")
                continue

            for i, (label, src) in enumerate(fixtures):
                p = tmp / f"neg_{code}_{i}.pleb"
                p.write_text(src, encoding="utf-8")
                res = run_cmd([compiler, "check", p])
                try:
                    assert_diag(res, code, f"{code}:{label}", kind="error")
                    neg_total += 1
                except AssertionError as exc:
                    failures.append(str(exc))

            fp = tmp / f"fix_{code}.pleb"
            fp.write_text(FIXED_COUNTERPARTS[code], encoding="utf-8")
            fres = run_cmd([compiler, "check", fp])
            if fres.returncode != 0 or fres.stdout or fres.stderr:
                failures.append(
                    f"[{code}:fixed] expected clean pass, got exit={fres.returncode} "
                    f"out={fres.stdout!r} err={fres.stderr!r}"
                )
            else:
                fix_total += 1

        # Linter warnings W101-W105
        lint_bad = tmp / "lint_bad.pleb"
        lint_bad.write_text(
            "const badConst = 1\n"
            "struct bad_type { a: int, }\n"
            "struct HTTPServer { a: int, }\n"
            "func badFunc(badLocal: int) int { return badLocal }\n"
            "func main() err { return noerr }\n",
            encoding="utf-8",
        )
        default_res = run_cmd([compiler, "check", lint_bad])
        if default_res.returncode != 0 or default_res.stdout or default_res.stderr:
            failures.append(
                f"[lint-default-silent] default `pleb check` must be silent, got "
                f"exit={default_res.returncode} out={default_res.stdout!r} err={default_res.stderr!r}"
            )
        lint_res = run_cmd([compiler, "check", "--lint", lint_bad])
        for wcode in ("W101", "W102", "W103", "W104", "W105"):
            try:
                assert_diag(lint_res, wcode, f"lint:{wcode}", kind="warning")
            except AssertionError as exc:
                failures.append(str(exc))

        lint_ok = tmp / "lint_ok.pleb"
        lint_ok.write_text(
            "const MAX_ITEMS = 1\n"
            "struct HttpServer { a: int, }\n"
            "func good_func(good_local: int) int { return good_local }\n"
            "func main() err { return noerr }\n",
            encoding="utf-8",
        )
        lint_ok_res = run_cmd([compiler, "check", "--lint", lint_ok])
        if lint_ok_res.returncode != 0 or lint_ok_res.stdout or lint_ok_res.stderr:
            failures.append(
                f"[lint-clean] expected empty output, got exit={lint_ok_res.returncode} "
                f"out={lint_ok_res.stdout!r} err={lint_ok_res.stderr!r}"
            )

        # S4 OS-error propagation binary test
        s4_src = tmp / "s4_os.pleb"
        s4_bin = tmp / "s4_os"
        s4_dir = tmp / "s4_data"
        s4_dir.mkdir()
        s4_src.write_text(S4_OS_PROGRAM, encoding="utf-8")
        built = run_cmd([compiler, "build", s4_src, "-o", s4_bin])
        if built.returncode != 0:
            failures.append(f"[s4-build] failed:\n{built.stdout}{built.stderr}")
        else:
            ran = run_cmd([s4_bin, s4_dir])
            if ran.returncode != 0 or ran.stdout.strip() != "S4_OK":
                failures.append(f"[s4-run] exit={ran.returncode} out={ran.stdout!r} err={ran.stderr!r}")

        if os.geteuid() != 0:
            locked = s4_dir / "noperm.txt"
            locked.write_text("secret", encoding="utf-8")
            os.chmod(locked, 0o000)
            try:
                eacces_src = tmp / "s4_eacces.pleb"
                eacces_bin = tmp / "s4_eacces"
                eacces_src.write_text(
                    "import std/io\nimport std/process\n"
                    "func main() err {\n"
                    "    args, e := process::args()\n"
                    "    if e != noerr { return e }\n"
                    "    body_text, r := io::read_file(args[0])\n"
                    '    if r == noerr || body_text != "" { return error("expected EACCES") }\n'
                    '    return io::print("EACCES_OK")\n'
                    "}\n",
                    encoding="utf-8",
                )
                b2 = run_cmd([compiler, "build", eacces_src, "-o", eacces_bin])
                if b2.returncode != 0:
                    failures.append(f"[s4-eacces-build] {b2.stdout}{b2.stderr}")
                else:
                    r2 = run_cmd([eacces_bin, locked])
                    if r2.returncode != 0 or r2.stdout.strip() != "EACCES_OK":
                        failures.append(f"[s4-eacces-run] exit={r2.returncode} out={r2.stdout!r} err={r2.stderr!r}")
            finally:
                os.chmod(locked, 0o600)

        if failures:
            print(f"Error matrix FAILED with {len(failures)} issue(s):", file=sys.stderr)
            for item in failures:
                print("---", file=sys.stderr)
                print(item, file=sys.stderr)
            return 1

    print(
        f"Error matrix OK: {len(ACTIVE_CODES)}/{len(ACTIVE_CODES)} codes "
        f"({neg_total} negative, {fix_total} fixed), 5/5 lint warnings (W101-W105), S4 OS-error tests PASS"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
