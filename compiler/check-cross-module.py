#!/usr/bin/env python3
"""Cross-module struct, choice, and type alias export verification suite.

    python3 compiler/check-cross-module.py COMPILER [TARGET]

Exercises multi-module builds, execution, formatting idempotence, negative
diagnostics, and Lean replay of a law certificate over an imported choice.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(cmd, cwd=None, timeout=120):
    return subprocess.run(
        cmd,
        cwd=cwd,
        env={"PATH": f"{Path.home() / '.elan' / 'bin'}:{Path.home() / '.local' / 'bin'}:/usr/bin:/bin"},
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def write_files(base, files):
    for rel, content in files.items():
        path = base / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8", newline="\n")


def expect_ok_run(compiler, target, work, name, files, expected_stdout):
    proj = work / name
    write_files(proj, files)
    out = proj / "app"
    res = run([str(compiler), target, str(proj / "main.pleb"), str(out)], cwd=proj)
    if res.returncode != 0:
        raise AssertionError(f"{name}: build failed ({res.returncode}):\n{res.stdout}\n{res.stderr}")
    exec_res = run([str(out)], cwd=proj)
    if exec_res.returncode != 0:
        raise AssertionError(f"{name}: run failed ({exec_res.returncode}):\n{exec_res.stdout}\n{exec_res.stderr}")
    if exec_res.stdout != expected_stdout:
        raise AssertionError(f"{name}: stdout mismatch:\nexpected: {expected_stdout!r}\ngot:      {exec_res.stdout!r}")
    return proj


def expect_fmt_idempotent(compiler, files_to_check):
    for path in files_to_check:
        orig = path.read_text(encoding="utf-8")
        res1 = run([str(compiler), "fmt", str(path)])
        if res1.returncode != 0:
            raise AssertionError(f"fmt pass 1 failed on {path}:\n{res1.stderr}")
        once = path.read_text(encoding="utf-8")
        res2 = run([str(compiler), "fmt", str(path)])
        if res2.returncode != 0:
            raise AssertionError(f"fmt pass 2 failed on {path}:\n{res2.stderr}")
        twice = path.read_text(encoding="utf-8")
        if once != twice:
            raise AssertionError(f"fmt not idempotent on {path}:\n--- once ---\n{once}\n--- twice ---\n{twice}")
        if not orig:
            raise AssertionError(f"empty file {path}")


def expect_reject(compiler, target, work, name, files, code):
    proj = work / name
    write_files(proj, files)
    out = proj / "app"
    res = run([str(compiler), target, str(proj / "main.pleb"), str(out)], cwd=proj)
    combined = res.stdout + res.stderr
    if res.returncode == 0 or out.exists():
        raise AssertionError(f"{name}: expected {code} rejection, but build succeeded")
    if f"error {code}:" not in combined and f"{code} " not in combined:
        raise AssertionError(f"{name}: expected {code}, got:\n{combined}")


def verify_cross_module_law(compiler, work):
    proj = work / "law_choice"
    write_files(
        proj,
        {
            "types.pleb": (
                "choice Color {\n"
                "    red,\n"
                "    green,\n"
                "    rgb(int, int, int),\n"
                "}\n"
            ),
            "main.pleb": (
                "import types\n"
                "\n"
                "func score(c: types::Color) int {\n"
                "    return case c {\n"
                "        red => 1,\n"
                "        green => 2,\n"
                "        rgb(r, g, b) => r + g + b,\n"
                "    }\n"
                "}\n"
                "\n"
                "law red_score { score(types::Color.red) == 1 }\n"
                "proof { done }\n"
                "\n"
                "law rgb_score { for r: int, g: int, b: int: score(types::Color::rgb(r, g, b)) == r + g + b }\n"
                "proof { done }\n"
                "\n"
                "law score_total { for c: types::Color: score(c) == score(c) }\n"
                "proof {\n"
                "    cases c {\n"
                "        case red { done }\n"
                "        case green { done }\n"
                "        case rgb(r, g, b) { done }\n"
                "    }\n"
                "}\n"
            ),
        },
    )
    res = run([str(compiler), "check", "--certificates", str(proj / "main.pleb")], cwd=proj)
    if res.returncode != 0:
        raise AssertionError(f"law_choice check failed:\n{res.stdout}\n{res.stderr}")
    certs = [line for line in res.stdout.splitlines() if line.startswith("certificate ")]
    if not certs:
        raise AssertionError(f"law_choice produced no certificate:\n{res.stdout}")
    cert_dir = work / "law_certs"
    cert_dir.mkdir(parents=True, exist_ok=True)
    (cert_dir / "cross-module.cert").write_text("\n".join(certs) + "\n", encoding="utf-8")
    lean = shutil.which("lean") or str(Path.home() / ".local" / "bin" / "lean")
    if Path(lean).exists() or shutil.which("lean"):
        replay = run(["sh", str(ROOT / "hardening" / "replay-certificates.sh"), str(cert_dir)])
        if replay.returncode != 0:
            raise AssertionError(f"law_choice Lean replay failed:\n{replay.stdout}\n{replay.stderr}")
    else:
        print("note: lean not found, skipping certificate replay")


def main():
    if len(sys.argv) < 2 or len(sys.argv) > 3:
        sys.exit("usage: check-cross-module.py COMPILER [TARGET]")
    compiler = Path(sys.argv[1]).resolve()
    target = sys.argv[2] if len(sys.argv) == 3 else "linux-x86_64"
    with tempfile.TemporaryDirectory(prefix="pleb-xmod-") as tmp:
        work = Path(tmp)

        # 1. Core cross-module structs, equality, to_str, defaults, &mut, choices, aliases
        proj = expect_ok_run(
            compiler,
            target,
            work,
            "core",
            {
                "geo.pleb": (
                    "type Coord = int\n"
                    "\n"
                    "struct Point {\n"
                    "    x: Coord,\n"
                    "    y: Coord,\n"
                    "}\n"
                    "\n"
                    "type Pair = (Point, Coord)\n"
                    "\n"
                    "choice Res {\n"
                    "    ok(Point),\n"
                    "    fail(str),\n"
                    "    empty,\n"
                    "}\n"
                    "\n"
                    "func make_point(x: Coord, y: Coord) Point {\n"
                    "    return Point{x: x, y: y}\n"
                    "}\n"
                    "\n"
                    "func shift(p: &mut Point, dx: int, dy: int) {\n"
                    "    p.x = p.x + dx\n"
                    "    p.y = p.y + dy\n"
                    "}\n"
                ),
                "main.pleb": (
                    "import std/io\n"
                    "import geo\n"
                    "\n"
                    "func make_origin() geo::Point {\n"
                    "    p: geo::Point\n"
                    "    return p\n"
                    "}\n"
                    "\n"
                    "func unwrap(r: geo::Res) str {\n"
                    "    return case r {\n"
                    "        ok(p) => p.to_str(),\n"
                    "        fail(msg) => \"fail:\" + msg,\n"
                    "        empty => \"empty\",\n"
                    "    }\n"
                    "}\n"
                    "\n"
                    "func main() err {\n"
                    "    a := geo::make_point(3, 4)\n"
                    "    b := geo::Point{x: 3, y: 4}\n"
                    "    o := make_origin()\n"
                    "    c: geo::Coord = 7\n"
                    "    pair: geo::Pair = (b.clone(), c)\n"
                    "    if a != b { return error(\"equality failed\") }\n"
                    "    geo::shift(&mut b, 10, -2)\n"
                    "    r1 := geo::Res.ok(b.clone())\n"
                    "    r2 := geo::Res::fail(\"nope\")\n"
                    "    r3 := geo::Res.empty\n"
                    "    ctor: func(geo::Point) geo::Res = geo::Res.ok\n"
                    "    r4 := ctor(o.clone())\n"
                    "    err1 := io::print(a.to_str())\n"
                    "    if err1 != noerr { return err1 }\n"
                    "    err2 := io::print(o.to_str())\n"
                    "    if err2 != noerr { return err2 }\n"
                    "    err3 := io::print(pair.1.to_str())\n"
                    "    if err3 != noerr { return err3 }\n"
                    "    err4 := io::print(unwrap(r1))\n"
                    "    if err4 != noerr { return err4 }\n"
                    "    err5 := io::print(unwrap(r2))\n"
                    "    if err5 != noerr { return err5 }\n"
                    "    err6 := io::print(unwrap(r3))\n"
                    "    if err6 != noerr { return err6 }\n"
                    "    return io::print(unwrap(r4))\n"
                    "}\n"
                ),
            },
            (
                "Point{x: 3, y: 4}\n"
                "Point{x: 0, y: 0}\n"
                "7\n"
                "Point{x: 13, y: 2}\n"
                "fail:nope\n"
                "empty\n"
                "Point{x: 0, y: 0}\n"
            ),
        )
        expect_fmt_idempotent(compiler, [proj / "geo.pleb", proj / "main.pleb"])

        # 2. Transitive 3-module chain & diamond import (with distinct aliases!)
        expect_ok_run(
            compiler,
            target,
            work,
            "diamond",
            {
                "base.pleb": (
                    "struct Vec2 {\n"
                    "    x: int,\n"
                    "    y: int,\n"
                    "}\n"
                    "func mk(x: int, y: int) Vec2 { return Vec2{x: x, y: y} }\n"
                ),
                "sub/base.pleb": (
                    "struct Other {\n"
                    "    v: int,\n"
                    "}\n"
                ),
                "mid.pleb": (
                    "import base\n"
                    "struct Box {\n"
                    "    corner: base::Vec2,\n"
                    "}\n"
                    "func make_box(x: int, y: int) Box { return Box{corner: base::mk(x, y)} }\n"
                    "func get_corner(b: Box) base::Vec2 { return b.corner }\n"
                ),
                "main.pleb": (
                    "import std/io\n"
                    "import mid\n"
                    "import base\n"
                    "func main() err {\n"
                    "    b := mid::make_box(5, 6)\n"
                    "    v1 := mid::get_corner(b.clone())\n"
                    "    v2 := base::Vec2{x: 5, y: 6}\n"
                    "    if v1 != v2 { return error(\"diamond mismatch\") }\n"
                    "    if b.corner.x != 5 { return error(\"transitive field mismatch\") }\n"
                    "    return io::print(v1.to_str() + \" \" + b.corner.y.to_str())\n"
                    "}\n"
                ),
            },
            "Vec2{x: 5, y: 6} 6\n",
        )

        # 3. Transitive visibility isolation (unimported transitive type must fail E002)
        expect_reject(
            compiler,
            target,
            work,
            "neg_transitive",
            {
                "a.pleb": "struct Secret { n: int, }\n",
                "b.pleb": "import a\nfunc make() a::Secret { return a::Secret{n: 1} }\n",
                "main.pleb": (
                    "import b\n"
                    "func main() err {\n"
                    "    s: a::Secret = b::make()\n"
                    "    return noerr\n"
                    "}\n"
                ),
            },
            "E002",
        )

        # 4. Negative diagnostics
        expect_reject(
            compiler,
            target,
            work,
            "neg_type",
            {
                "m.pleb": "struct Ok { x: int, }\n",
                "main.pleb": "import m\nfunc main() err {\n    x: m::Missing\n    return noerr\n}\n",
            },
            "E002",
        )
        expect_reject(
            compiler,
            target,
            work,
            "neg_field",
            {
                "m.pleb": "struct Pt { x: int, }\n",
                "main.pleb": (
                    "import m\n"
                    "func main() err {\n"
                    "    p := m::Pt{x: 1}\n"
                    "    y := p.z\n"
                    "    return noerr\n"
                    "}\n"
                ),
            },
            "E008",
        )
        expect_reject(
            compiler,
            target,
            work,
            "neg_variant",
            {
                "m.pleb": "choice C { a, b, }\n",
                "main.pleb": (
                    "import m\n"
                    "func main() err {\n"
                    "    c := m::C.nope\n"
                    "    return noerr\n"
                    "}\n"
                ),
            },
            "E013",
        )
        expect_reject(
            compiler,
            target,
            work,
            "neg_nonexhaustive",
            {
                "m.pleb": "choice C { a, b, }\n",
                "main.pleb": (
                    "import m\n"
                    "func main() err {\n"
                    "    c := m::C.a\n"
                    "    n := case c { a => 1 }\n"
                    "    return noerr\n"
                    "}\n"
                ),
            },
            "E013",
        )
        expect_reject(
            compiler,
            target,
            work,
            "neg_ref_stored",
            {
                "m.pleb": "type RefInt = &int\n",
                "main.pleb": (
                    "import m\n"
                    "struct Bad { r: m::RefInt, }\n"
                    "func main() err { return noerr }\n"
                ),
            },
            "E033",
        )
        expect_reject(
            compiler,
            target,
            work,
            "neg_ref_returned",
            {
                "m.pleb": "type RefInt = &int\n",
                "main.pleb": (
                    "import m\n"
                    "func bad(x: &int) m::RefInt { return x }\n"
                    "func main() err { return noerr }\n"
                ),
            },
            "E034",
        )

        # 5. Cross-module choice law + Lean certificate replay
        verify_cross_module_law(compiler, work)

    print("Cross-module type export suite passed (10 checks)")


if __name__ == "__main__":
    main()
