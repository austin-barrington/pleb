#!/usr/bin/env python3
"""5-Layer Safety-vs.-Speed ablation matrix (Track 7-P3).

Benchmarks all 8 workloads across:
  1. Dynamic storage verifier: checked_storage=1 (-O2) vs checked_storage=0 (-O2)
  2. Overflow-safe int:        -O2 (i64 + jo bignum) vs -O2 --bench-wrap-int
  3. Array bounds safety:      -O2 --no-bce vs -O2 (proved-safe BCE)
  4. Value-semantics CoW & RC: -O2 --no-rc-elide vs -O2 (S1 ownership elision)
  5. Total error channel (S4): Pleb -O2 vs C gcc -O2

Also records Pleb -O0 baseline so the full -O0 -> -O2 -> C story is explicit.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "hardening"
BENCH_V2 = BENCH / "benchmarks"

WORKLOADS = [
    ("squares", BENCH, []),
    ("filter", BENCH, []),
    ("nbody", BENCH_V2, []),
    ("map_churn", BENCH_V2, []),
    ("json_roundtrip", BENCH_V2, []),
    ("sha256_throughput", BENCH_V2, ["-l", str(ROOT / "compiler")]),
    ("channel_pool", BENCH_V2, []),
    ("zlib_decompress", BENCH_V2, []),
]


def run_timed(args, env, cwd=None):
    start = time.perf_counter()
    res = subprocess.run(
        args,
        check=True,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    return time.perf_counter() - start, res.stdout


def build_checked_compiler(pleb, work, env):
    src = work / "checked-src"
    shutil.copytree(ROOT / "compiler", src / "compiler")
    shutil.copytree(ROOT / "std", src / "std")
    for rel in ("compiler/ir.pleb", "compiler/emit.pleb", "compiler/emit_a64.pleb"):
        p = src / rel
        text = p.read_text(encoding="utf-8")
        new_text, count = re.subn(
            r"^const checked_storage = 0$",
            "const checked_storage = 1",
            text,
            flags=re.MULTILINE,
        )
        if count == 0:
            raise SystemExit(f"{p}: no column-0 `const checked_storage = 0` found")
        p.write_text(new_text, encoding="utf-8")
    out = work / "pleb-checked"
    subprocess.run(
        ["/usr/bin/env", "-i", str(pleb), "linux-x86_64", "compiler/main_linux.pleb", str(out)],
        cwd=src,
        check=True,
        env=env,
    )
    out.chmod(0o755)
    return out


def ratio(num, den):
    if den <= 0:
        return "n/a"
    return f"{num / den:.2f}x"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pleb", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--json", dest="json_out", type=Path, default=None)
    args = parser.parse_args()
    pleb = args.pleb.resolve()
    if args.samples < 1:
        parser.error("--samples must be positive")

    configs = [
        ("pleb_O0", lambda src, extra, out, chk: [str(pleb), "build", str(src), "-O0", "--no-cache", *extra, "-o", str(out)]),
        ("pleb_O2", lambda src, extra, out, chk: [str(pleb), "build", str(src), "-O2", "--no-cache", *extra, "-o", str(out)]),
        ("pleb_O2_checked_storage", lambda src, extra, out, chk: [str(chk), "build", str(src), "-O2", "--no-cache", *extra, "-o", str(out)]),
        ("pleb_O2_wrap_int", lambda src, extra, out, chk: [str(pleb), "build", str(src), "-O2", "--bench-wrap-int", "--no-cache", *extra, "-o", str(out)]),
        ("pleb_O2_no_bce", lambda src, extra, out, chk: [str(pleb), "build", str(src), "-O2", "--no-bce", "--no-cache", *extra, "-o", str(out)]),
        ("pleb_O2_no_rc_elide", lambda src, extra, out, chk: [str(pleb), "build", str(src), "-O2", "--no-rc-elide", "--no-cache", *extra, "-o", str(out)]),
        ("c_gcc_O2", lambda src, extra, out, chk: ["gcc", "-O2", str(src), "-o", str(out)]),
    ]

    results = {}
    with tempfile.TemporaryDirectory(prefix="pleb-ablation-") as td:
        work = Path(td)
        env = dict(os.environ)
        env["PLEB_CACHE_DIR"] = str(work / "cache")
        print("Building temporary checked_storage=1 (-O2) compiler...")
        t0 = time.perf_counter()
        chk_pleb = build_checked_compiler(pleb, work, env)
        print(f"  built in {time.perf_counter() - t0:.2f}s")

        for name, src_dir, extra in WORKLOADS:
            pleb_src = src_dir / f"{name}.pleb"
            c_src = src_dir / f"{name}.c"
            if not c_src.is_file():
                c_src = BENCH_V2 / f"{name}.c"
            row = {}
            reference = None
            for cfg_name, cmd_fn in configs:
                if cfg_name == "c_gcc_O2":
                    if not c_src.is_file():
                        continue
                    src = c_src
                else:
                    src = pleb_src
                out = work / f"{name}-{cfg_name}"
                cmd = cmd_fn(src, extra, out, chk_pleb)
                subprocess.run(cmd, check=True, cwd=ROOT, env=env, stdout=subprocess.DEVNULL)
                times = []
                for _ in range(args.samples):
                    dt, stdout = run_timed([str(out)], env, cwd=ROOT)
                    if reference is None:
                        reference = stdout
                    elif stdout != reference:
                        raise SystemExit(
                            f"output mismatch on {name}/{cfg_name}: {stdout!r} != {reference!r}"
                        )
                    times.append(1000.0 * dt)
                med = statistics.median(times)
                row[cfg_name] = round(med, 3)
            results[name] = row

    print("\n## Safety-vs.-Speed Ablation Matrix (median ms, " + str(args.samples) + " samples)\n")
    print(
        "| Workload | Pleb -O0 | Pleb -O2 | Checked Storage (L1) | "
        "Wrap-Int (L2) | No-BCE (L3) | No-RC-Elide (L4) | C gcc -O2 (L5) |"
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for name, _, _ in WORKLOADS:
        r = results[name]
        o2 = r["pleb_O2"]
        chk = r["pleb_O2_checked_storage"]
        wi = r["pleb_O2_wrap_int"]
        nb = r["pleb_O2_no_bce"]
        nr = r["pleb_O2_no_rc_elide"]
        c = r.get("c_gcc_O2")
        c_cell = f"{c:.2f} ({ratio(o2, c)})" if c is not None else "n/a"
        print(
            f"| `{name}` | {r['pleb_O0']:.2f} | {o2:.2f} | "
            f"{chk:.2f} ({ratio(chk, o2)}) | "
            f"{wi:.2f} ({ratio(o2, wi)}) | "
            f"{nb:.2f} ({ratio(nb, o2)}) | "
            f"{nr:.2f} ({ratio(nr, o2)}) | "
            f"{c_cell} |"
        )

    print("\nLegend:")
    print("- L1 Checked Storage ratio = `checked_storage=1 / -O2` (overhead of dynamic tag/RC/bounds verifier).")
    print("- L2 Wrap-Int ratio        = `-O2 / --bench-wrap-int` (cost of overflow-safe i64+bignum `jo` checks).")
    print("- L3 No-BCE ratio          = `--no-bce / -O2` (speedup from proved-safe bounds-check elimination).")
    print("- L4 No-RC-Elide ratio     = `--no-rc-elide / -O2` (speedup from S1 ownership RC/unique elision).")
    print("- L5 C gcc -O2 ratio       = `Pleb -O2 / C gcc -O2` (end-to-end ratio incl. S4 total error channel).")

    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps({"samples": args.samples, "results": results}, indent=2) + "\n",
            encoding="utf-8",
        )


if __name__ == "__main__":
    main()
