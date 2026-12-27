#!/usr/bin/env python3
"""Build and time equivalent Pleb, C, Rust, and Go programs on the same host.

Backward-compatible default mode (`--pleb PATH --samples N`) runs `squares`
and `filter` in CSV format. Pass `--suite full` for all 7 hot-path workloads,
`--self-host` for Stage 2 -> Stage 3 timing/RSS/size, and `--json OUT` to
write structured JSON evidence.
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
BENCH = Path(__file__).resolve().parent
BENCH_V2 = BENCH / "benchmarks"

CORE_WORKLOADS = {
    "squares": (b"9000450005000\n", BENCH, []),
    "filter": (b"1563750\n", BENCH, []),
}

FULL_WORKLOADS = {
    "squares": (b"9000450005000\n", BENCH, []),
    "filter": (b"1563750\n", BENCH, []),
    "nbody": (None, BENCH_V2, []),
    "map_churn": (b"40000 13497500\n", BENCH_V2, []),  # checked dynamically below
    "json_roundtrip": (None, BENCH_V2, []),
    "sha256_throughput": (None, BENCH_V2, ["-l", str(ROOT / "compiler")]),
    "channel_pool": (b"50005000\n", BENCH_V2, []),
    "zlib_decompress": (None, BENCH_V2, []),
}


def run_timed(args, env, output=False, cwd=None):
    start = time.perf_counter()
    result = subprocess.run(
        args,
        check=True,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE if output else subprocess.DEVNULL,
        stderr=subprocess.PIPE if output else None,
    )
    return time.perf_counter() - start, result.stdout if output else b""


def p95(values):
    if len(values) == 1:
        return values[0]
    ordered = sorted(values)
    idx = min(len(ordered) - 1, int(round(0.95 * (len(ordered) - 1))))
    return ordered[idx]


def max_rss_kb(args, env, cwd=None):
    res = subprocess.run(
        ["/usr/bin/time", "-f", "MAXRSS_KB=%M", *args],
        check=True,
        cwd=cwd,
        env=env,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.PIPE,
        text=True,
    )
    m = re.search(r"MAXRSS_KB=(\d+)", res.stderr)
    return int(m.group(1)) if m else 0


def measure_self_host(pleb, env):
    with tempfile.TemporaryDirectory(prefix="pleb-selfhost-bench-") as td:
        work = Path(td)
        shutil.copytree(ROOT / "compiler", work / "compiler")
        shutil.copytree(ROOT / "std", work / "std")
        out_bin = work / "pleb-stage3"
        start = time.perf_counter()
        res = subprocess.run(
            ["/usr/bin/time", "-f", "MAXRSS_KB=%M", str(pleb), "linux-x86_64", "compiler/main_linux.pleb", str(out_bin)],
            check=True,
            cwd=work,
            env=env,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            text=True,
        )
        elapsed = time.perf_counter() - start
        m = re.search(r"MAXRSS_KB=(\d+)", res.stderr)
        rss_kb = int(m.group(1)) if m else 0
        size_bytes = out_bin.stat().st_size
    return {
        "compile_s": round(elapsed, 2),
        "max_rss_mib": round(rss_kb / 1024.0, 1),
        "binary_bytes": size_bytes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--pleb", type=Path, default=None, help="path to self-hosted pleb executable")
    parser.add_argument("--suite", choices=("core", "full"), default="core")
    parser.add_argument("--self-host", action="store_true", help="measure Stage 2 -> Stage 3 time, RSS, binary size")
    parser.add_argument("--json", dest="json_out", type=Path, default=None, help="write structured JSON report")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.pleb is not None:
        pleb = args.pleb.resolve()
    elif os.environ.get("PLEB"):
        pleb = Path(os.environ["PLEB"]).resolve()
    elif found := shutil.which("pleb"):
        pleb = Path(found).resolve()
    else:
        raise SystemExit("pleb executable not found; pass --pleb PATH or set PLEB")
    if not pleb.is_file() or not os.access(pleb, os.X_OK):
        raise SystemExit(f"expected an executable pleb compiler at {pleb}")
    os.chdir(ROOT)
    print(subprocess.check_output([pleb, "--version"], text=True).splitlines()[0])
    print(subprocess.check_output(["rustc", "--version"], text=True).strip())
    print(subprocess.check_output(["go", "version"], text=True).strip())
    if args.suite == "full":
        print(subprocess.check_output(["gcc", "--version"], text=True).splitlines()[0])

    workloads = CORE_WORKLOADS if args.suite == "core" else FULL_WORKLOADS
    langs = (("Pleb", "pleb"), ("Rust", "rs"), ("Go", "go")) if args.suite == "core" else (
        ("Pleb", "pleb"), ("C", "c"), ("Rust", "rs"), ("Go", "go")
    )
    records = []

    with tempfile.TemporaryDirectory(prefix="pleb-bench-") as directory:
        tmp = Path(directory)
        env = dict(os.environ)
        env["GOCACHE"] = str(tmp / "go-cache")
        env["PLEB_CACHE_DIR"] = str(tmp / "pleb-cache")
        if args.suite == "core":
            print("workload,language,median_compile_ms,median_execute_ms")
        else:
            print("workload,language,median_compile_ms,median_execute_ms,p95_execute_ms,max_rss_mib,binary_bytes")

        for name, (expected, src_dir, pleb_extra) in workloads.items():
            # Fix map_churn expected output dynamically across languages.
            reference = expected
            if name == "map_churn":
                reference = b"4000 13496500\n"
            for lang, ext in langs:
                source = src_dir / f"{name}.{ext}"
                if not source.is_file() and (BENCH_V2 / f"{name}.{ext}").is_file():
                    source = BENCH_V2 / f"{name}.{ext}"
                if not source.is_file() and (BENCH / f"{name}.{ext}").is_file():
                    source = BENCH / f"{name}.{ext}"
                if not source.is_file():
                    continue
                binary = tmp / f"{name}-{ext}"
                build = {
                    "Pleb": [str(pleb), "build", str(source), "-O2", *pleb_extra, "-o", str(binary)],
                    "C": ["gcc", "-O2", str(source), "-o", str(binary)],
                    "Rust": ["rustc", "-C", "opt-level=2", str(source), "-o", str(binary)],
                    "Go": ["go", "build", "-o", str(binary), str(source)],
                }[lang]
                run_timed(build, env)
                compile_times = [run_timed(build, env)[0] for _ in range(args.samples)]
                run_times = []
                for _ in range(args.samples):
                    elapsed, stdout = run_timed([str(binary)], env, output=True)
                    if reference is None:
                        reference = stdout
                    elif stdout != reference:
                        raise SystemExit(f"{name}/{lang} returned {stdout!r}, expected {reference!r}")
                    run_times.append(elapsed)
                med_c = 1000.0 * statistics.median(compile_times)
                med_e = 1000.0 * statistics.median(run_times)
                p95_e = 1000.0 * p95(run_times)
                if args.suite == "core":
                    print(f"{name},{lang},{med_c:.3f},{med_e:.3f}")
                    records.append({
                        "workload": name, "language": lang,
                        "median_compile_ms": round(med_c, 3),
                        "median_execute_ms": round(med_e, 3),
                    })
                else:
                    rss_mib = max_rss_kb([str(binary)], env) / 1024.0
                    bsize = binary.stat().st_size
                    print(f"{name},{lang},{med_c:.3f},{med_e:.3f},{p95_e:.3f},{rss_mib:.1f},{bsize}")
                    records.append({
                        "workload": name, "language": lang,
                        "median_compile_ms": round(med_c, 3),
                        "median_execute_ms": round(med_e, 3),
                        "p95_execute_ms": round(p95_e, 3),
                        "max_rss_mib": round(rss_mib, 1),
                        "binary_bytes": bsize,
                    })

        self_host = None
        if args.self_host:
            self_host = measure_self_host(pleb, env)
            print(
                f"self_host,Pleb,compile_s={self_host['compile_s']},"
                f"max_rss_mib={self_host['max_rss_mib']},binary_bytes={self_host['binary_bytes']}"
            )

    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps({"suite": args.suite, "samples": args.samples, "results": records, "self_host": self_host}, indent=2) + "\n",
            encoding="utf-8",
        )


if __name__ == "__main__":
    main()
