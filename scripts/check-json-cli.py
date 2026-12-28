#!/usr/bin/env python3
"""Verify structured `--format json` CLI output and `pleb init --ai` scaffolding.

    python3 scripts/check-json-cli.py /path/to/pleb

Checks:
  1. `pleb check --format json` on valid code -> `{ok: true, diagnostics: []}` (exit 0).
  2. `pleb check --format json` on `E005`, `E038`, `E302` -> exact schema with
     `code`, `severity`, `file`, `line`, `col`, `end_line`, `end_col`, `message`, `hint`.
  3. `pleb check --lint --format json` on `W101`-`W105` -> `{ok: true, diagnostics: [...]}`
     with `severity: "warning"` for every warning code `W101`..`W105`.
  4. `pleb test --format json` with `PROVED` laws, passing `test_*`, and failing `test_*`
     -> exact schema `{ok, summary, results: [{name, kind, status, file, line, duration_ms, error}]}`.
  5. `pleb init --ai` and `pleb init --ai --claude` scaffold `AGENTS.md` / `CLAUDE.md`
     referencing `/llm/lang-brief.md`, `--format json`, and law-first `pleb test`
     with zero comparisons to other programming languages.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

FORBIDDEN_LANGS = re.compile(
    r"\b(rust|golang|go\s+language|python|javascript|typescript|c\+\+|cpp|java|haskell|ocaml|zig|odin|kotlin|swift|scala|elixir|erlang)\b",
    re.IGNORECASE,
)


def run_pleb(pleb: Path, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(pleb), *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )


def assert_diag_schema(d: dict) -> None:
    required = {"code", "severity", "file", "line", "col", "end_line", "end_col", "message", "hint"}
    missing = required - set(d.keys())
    assert not missing, f"missing diagnostic keys {missing} in {d}"
    assert isinstance(d["code"], str) and d["code"], d
    assert d["severity"] in ("error", "warning"), d
    assert isinstance(d["file"], str) and d["file"], d
    for k in ("line", "col", "end_line", "end_col"):
        assert isinstance(d[k], int) and d[k] >= 1, f"{k} must be >= 1 in {d}"
    assert isinstance(d["message"], str) and d["message"], d
    assert isinstance(d["hint"], str), d


def check_valid(pleb: Path, tmp: Path) -> None:
    f = tmp / "valid.pleb"
    f.write_text('import std/io\n\nfunc main() err {\n    return io::print("ok")\n}\n', encoding="utf-8")
    r = run_pleb(pleb, "check", "--format", "json", str(f))
    assert r.returncode == 0, f"expected 0, got {r.returncode}: {r.stdout} {r.stderr}"
    data = json.loads(r.stdout)
    assert data == {"ok": True, "diagnostics": []}, f"unexpected valid output: {data}"
    print("  [ok] check --format json (valid)")


def check_errors(pleb: Path, tmp: Path) -> None:
    cases = {
        "E005": (
            'import std/io\n\nfunc main() err {\n    e := io::print("hi")\n    return noerr\n}\n'
        ),
        "E038": (
            'func take(s: str) {}\n\nfunc main() err {\n    x := "hi"\n    take(x)\n    take(x)\n    return noerr\n}\n'
        ),
        "E302": (
            'func main() err {\n    s := "a\\nb"\n    return noerr\n}\n'
        ),
    }
    for want_code, src in cases.items():
        f = tmp / f"err_{want_code}.pleb"
        f.write_text(src, encoding="utf-8")
        r = run_pleb(pleb, "check", "--format", "json", str(f))
        assert r.returncode == 1, f"{want_code}: expected exit 1, got {r.returncode}: {r.stdout} {r.stderr}"
        data = json.loads(r.stdout)
        assert data["ok"] is False, f"{want_code}: expected ok=false: {data}"
        assert len(data["diagnostics"]) >= 1, f"{want_code}: expected diagnostics: {data}"
        d = data["diagnostics"][0]
        assert_diag_schema(d)
        assert d["code"] == want_code, f"expected {want_code}, got {d}"
        assert d["severity"] == "error", d
        print(f"  [ok] check --format json ({want_code} @ L{d['line']}:{d['col']})")


def check_lint_warnings(pleb: Path, tmp: Path) -> None:
    src = (
        "const badConst = 1\n"
        "struct bad_type {\n"
        "    x: int,\n"
        "}\n"
        "struct HTTPServer {\n"
        "    port: int,\n"
        "}\n"
        "func badFunc(badParam: int) int {\n"
        "    return badParam\n"
        "}\n"
    )
    f = tmp / "lint_all.pleb"
    f.write_text(src, encoding="utf-8")
    r = run_pleb(pleb, "check", "--lint", "--format", "json", str(f))
    assert r.returncode == 0, f"lint should exit 0, got {r.returncode}: {r.stdout} {r.stderr}"
    data = json.loads(r.stdout)
    assert data["ok"] is True, f"lint warnings should keep ok=true: {data}"
    codes = {d["code"] for d in data["diagnostics"]}
    for d in data["diagnostics"]:
        assert_diag_schema(d)
        assert d["severity"] == "warning", d
    expected = {"W101", "W102", "W103", "W104", "W105"}
    missing = expected - codes
    assert not missing, f"missing lint warning codes {missing}, got {codes}: {data}"
    print(f"  [ok] check --lint --format json (all warnings: {sorted(codes)})")


def check_test_json(pleb: Path, tmp: Path) -> None:
    proj = tmp / "tests_proj"
    proj.mkdir()
    pass_file = proj / "ok_test.pleb"
    pass_file.write_text(
        "func clamp_nonneg(x: int) int {\n"
        "    if x < 0 { return 0 }\n"
        "    return x\n"
        "}\n\n"
        "law clamp_nonneg_ge_zero(x: int) {\n"
        "    clamp_nonneg(x) >= 0\n"
        "}\n\n"
        "func test_clamp_positive() err {\n"
        "    if clamp_nonneg(-3) != 0 { return error(\"mismatch\") }\n"
        "    return noerr\n"
        "}\n",
        encoding="utf-8",
    )
    r = run_pleb(pleb, "test", "--format", "json", str(pass_file))
    assert r.returncode == 0, f"test pass expected 0, got {r.returncode}: {r.stdout} {r.stderr}"
    data = json.loads(r.stdout)
    assert data["ok"] is True, data
    assert data["summary"]["proved"] == 1, data
    assert data["summary"]["passed"] == 1, data
    assert data["summary"]["failed"] == 0, data
    assert data["summary"]["total"] == 2, data
    required_keys = {"name", "kind", "status", "file", "line", "duration_ms", "error"}
    by_name = {res["name"]: res for res in data["results"]}
    for name, res in by_name.items():
        assert required_keys.issubset(res.keys()), f"missing keys in {res}"
        assert isinstance(res["line"], int) and res["line"] >= 1, res
        assert isinstance(res["duration_ms"], int) and res["duration_ms"] >= 0, res
    assert by_name["clamp_nonneg_ge_zero"]["kind"] == "law" and by_name["clamp_nonneg_ge_zero"]["status"] == "PROVED"
    assert by_name["test_clamp_positive"]["kind"] == "test" and by_name["test_clamp_positive"]["status"] == "PASS"
    print("  [ok] test --format json (PROVED law + PASS test_*)")

    fail_file = proj / "fail_test.pleb"
    fail_file.write_text(
        "func test_fails() err {\n"
        "    return error(\"boom\")\n"
        "}\n",
        encoding="utf-8",
    )
    r2 = run_pleb(pleb, "test", "--format", "json", str(fail_file))
    assert r2.returncode == 1, f"test fail expected 1, got {r2.returncode}: {r2.stdout} {r2.stderr}"
    d2 = json.loads(r2.stdout)
    assert d2["ok"] is False and d2["summary"]["failed"] == 1, d2
    fr = d2["results"][0]
    assert fr["name"] == "test_fails" and fr["status"] == "FAIL" and "boom" in (fr["error"] or ""), fr
    print("  [ok] test --format json (FAIL test_*)")

    bad_law = proj / "badlaw_test.pleb"
    bad_law.write_text(
        "func add_one(x: int) int {\n"
        "    return x + 1\n"
        "}\n\n"
        "law wrong(x: int) {\n"
        "    add_one(x) == x\n"
        "}\n"
        "proof {\n"
        "    done\n"
        "}\n",
        encoding="utf-8",
    )
    r3 = run_pleb(pleb, "test", "--format", "json", str(bad_law))
    assert r3.returncode == 1, f"bad law expected 1, got {r3.returncode}: {r3.stdout} {r3.stderr}"
    d3 = json.loads(r3.stdout)
    assert d3["ok"] is False and d3["summary"]["failed"] == 1, d3
    assert "E205" in (d3["results"][0]["error"] or ""), d3
    print("  [ok] test --format json (broken law E205)")


def check_init_ai(pleb: Path, tmp: Path) -> None:
    d1 = tmp / "ai_proj"
    r1 = run_pleb(pleb, "init", "--ai", str(d1))
    assert r1.returncode == 0, f"init --ai failed: {r1.stdout} {r1.stderr}"
    agents = d1 / "AGENTS.md"
    assert agents.is_file(), "AGENTS.md not created"
    assert not (d1 / "CLAUDE.md").exists(), "CLAUDE.md should not be created without --claude"
    text = agents.read_text(encoding="utf-8")
    for needle in ("/llm/lang-brief.md", "pleb check --format json", "pleb test --format json", "pleb fmt"):
        assert needle in text, f"AGENTS.md missing {needle!r}"
    bad = FORBIDDEN_LANGS.findall(text)
    assert not bad, f"AGENTS.md mentions other languages: {bad}"
    print("  [ok] pleb init --ai")

    d2 = tmp / "ai_claude_proj"
    r2 = run_pleb(pleb, "init", "--ai", "--claude", str(d2))
    assert r2.returncode == 0, f"init --ai --claude failed: {r2.stdout} {r2.stderr}"
    assert (d2 / "AGENTS.md").is_file() and (d2 / "CLAUDE.md").is_file()
    ctext = (d2 / "CLAUDE.md").read_text(encoding="utf-8")
    assert not FORBIDDEN_LANGS.findall(ctext), "CLAUDE.md mentions other languages"
    print("  [ok] pleb init --ai --claude")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    ns = parser.parse_args()
    pleb = ns.compiler.resolve()
    with tempfile.TemporaryDirectory(prefix="pleb-json-cli-") as td:
        tmp = Path(td)
        check_valid(pleb, tmp)
        check_errors(pleb, tmp)
        check_lint_warnings(pleb, tmp)
        check_test_json(pleb, tmp)
        check_init_ai(pleb, tmp)
    print("Structured JSON CLI & init --ai verification OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
