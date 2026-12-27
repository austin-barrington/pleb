#!/usr/bin/env python3
"""Negative mutation gate for S2 kernel certificate replay (Track 1D).

Proves that hardening/replay-certificates.sh catches deliberately broken proof
rules in compiler/proofs.pleb even when the broken compiler falsely accepts a
false law and emits a certificate for it.

For each mutation:
  1. Copy compiler/ and std/ to a scratch directory.
  2. Apply a targeted soundness-breaking mutation to compiler/proofs.pleb.
  3. Build the mutated compiler with the supplied self-hosted `pleb` binary.
  4. Verify the mutated compiler falsely accepts the corresponding false law
     and emits a certificate.
  5. Verify hardening/replay-certificates.sh REJECTS that certificate (exit != 0).
  6. Also verify the real (unmutated) compiler rejects the same false law.

Usage:
  python3 hardening/test-broken-kernel.py /path/to/pleb
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent

MUTATIONS = (
    (
        "int-lt-as-le",
        "compared = bool_term(k, big_cmp(x.2, y.2) < 0)",
        "compared = bool_term(k, big_cmp(x.2, y.2) <= 0)",
        "law false_lt { 3 < 3 }\nproof { done }\n",
    ),
    (
        "case-binder-shadows-const",
        "if constant_of(k, field_name.clone()) >= 0 {",
        "if false && constant_of(k, field_name.clone()) >= 0 {",
        "const k = 0\n"
        "choice Box { box(int), }\n"
        "func unbox(b: Box) int { return case b { box(v) => v, } }\n"
        "law false_shadow { for b: Box: unbox(b) == k }\n"
        "proof { cases b { case box(k) { done } } }\n",
    ),
    (
        "close-check-accepts-false",
        '    if action == "close-check" {\n        if take(k) == 0 {',
        '    if action == "close-check" {\n        if false && take(k) == 0 {',
        "law false_close { 1 == 2 }\nproof { done }\n",
    ),
)


def run_cmd(cmd, cwd=None, timeout=300):
    return subprocess.run(
        [str(c) for c in cmd],
        cwd=cwd,
        env={"PATH": f"{Path.home() / '.local' / 'bin'}:/usr/local/bin:/usr/bin:/bin"},
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    target = "linux-aarch64" if "aarch64" in run_cmd(["uname", "-m"]).stdout else "linux-x86_64"

    # First verify the real compiler rejects every false law probe.
    with tempfile.TemporaryDirectory(prefix="pleb-broken-kernel-") as tmp_str:
        tmp = Path(tmp_str)
        for name, old, new, false_law in MUTATIONS:
            probe = tmp / f"{name}.pleb"
            probe.write_text(false_law, encoding="utf-8")
            real_res = run_cmd([compiler, "check", "--certificates", probe])
            if real_res.returncode == 0 or "certificate law " in real_res.stdout:
                raise SystemExit(
                    f"[{name}] real compiler unexpectedly accepted false law:\n{real_res.stdout}{real_res.stderr}"
                )

            work = tmp / f"mut-{name}"
            work.mkdir()
            shutil.copytree(ROOT / "compiler", work / "compiler")
            shutil.copytree(ROOT / "std", work / "std")
            proofs_file = work / "compiler" / "proofs.pleb"
            src = proofs_file.read_text(encoding="utf-8")
            if src.count(old) != 1:
                raise SystemExit(f"[{name}] expected exactly 1 match for mutation target, found {src.count(old)}")
            proofs_file.write_text(src.replace(old, new, 1), encoding="utf-8")

            mut_bin = work / "pleb-mut"
            built = run_cmd(
                [compiler, target, "compiler/main_linux.pleb", mut_bin],
                cwd=work,
                timeout=300,
            )
            if built.returncode != 0:
                raise SystemExit(f"[{name}] failed to compile mutated compiler:\n{built.stdout}{built.stderr}")

            mut_res = run_cmd([mut_bin, "check", "--certificates", probe])
            if mut_res.returncode != 0 or "certificate law " not in mut_res.stdout:
                raise SystemExit(
                    f"[{name}] mutated compiler did not falsely emit certificate:\n"
                    f"exit={mut_res.returncode}\n{mut_res.stdout}{mut_res.stderr}"
                )

            cert_dir = work / "certs"
            cert_dir.mkdir()
            (cert_dir / f"{name}.cert").write_text(mut_res.stdout, encoding="utf-8")
            replay = run_cmd(["sh", ROOT / "hardening" / "replay-certificates.sh", cert_dir])
            if replay.returncode == 0:
                raise SystemExit(
                    f"[{name}] Lean certificate replay FAILED TO REJECT mutated certificate!\n{replay.stdout}{replay.stderr}"
                )
            print(f"[PASS] mutation {name}: mutated compiler accepted, Lean replay rejected (exit {replay.returncode})")

    print(f"Kernel mutation gate OK: {len(MUTATIONS)}/{len(MUTATIONS)} broken rules caught by Lean replay")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
