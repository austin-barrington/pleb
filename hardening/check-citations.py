#!/usr/bin/env python3
"""Mechanical anti-drift lock for compiler line citations in hardening/proofs/.

Scans every .lean and .bend file in hardening/proofs/ for citations of the form
`file.pleb:N` or `file.pleb:N-M` (where file.pleb resolves under compiler/ or
compiler/runtime/). Records and verifies:
  - cited line range exists inside the target file,
  - enclosing top-level `func` (or `<top>`), and
  - SHA-256 of the normalized cited text span.

Usage:
  python3 hardening/check-citations.py           # verify against citations.lock.json
  python3 hardening/check-citations.py --write   # regenerate citations.lock.json after audit
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
PROOFS_DIR = ROOT / "hardening" / "proofs"
LOCK_FILE = ROOT / "hardening" / "citations.lock.json"

CITE_RE = re.compile(
    r"\b(ownership|proofs|ir|emit|emit_a64|core_common|os_linux|control|defaults|checker|signatures|parser|lexer)\.pleb:(\d+)(?:-(\d+))?\b"
)
FUNC_RE = re.compile(r"^func\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(")


def resolve_source(stem: str) -> Path:
    if stem in ("core_common", "os_linux"):
        return ROOT / "compiler" / "runtime" / f"{stem}.pleb"
    return ROOT / "compiler" / f"{stem}.pleb"


def enclosing_func(lines, lineno: int) -> str:
    current = "<top>"
    for idx in range(min(lineno, len(lines))):
        m = FUNC_RE.match(lines[idx])
        if m:
            current = m.group(1)
    return current


def span_hash(lines, start: int, end: int) -> str:
    # Hash the exact cited range (trimmed trailing spaces per line).
    chunk = "\n".join(line.rstrip() for line in lines[start - 1 : end])
    return hashlib.sha256(chunk.encode("utf-8")).hexdigest()[:16]


def collect_citations():
    file_cache = {}
    entries = []
    seen = set()
    for proof_path in sorted(list(PROOFS_DIR.glob("*.lean")) + list(PROOFS_DIR.glob("*.bend"))):
        rel_proof = proof_path.relative_to(ROOT).as_posix()
        text = proof_path.read_text(encoding="utf-8")
        for match in CITE_RE.finditer(text):
            stem = match.group(1)
            start = int(match.group(2))
            end = int(match.group(3)) if match.group(3) else start
            key = (rel_proof, stem, start, end)
            if key in seen:
                continue
            seen.add(key)
            src_path = resolve_source(stem)
            if src_path not in file_cache:
                file_cache[src_path] = src_path.read_text(encoding="utf-8").splitlines()
            lines = file_cache[src_path]
            if start < 1 or end < start or end > len(lines):
                raise SystemExit(
                    f"{rel_proof}: citation {stem}.pleb:{start}-{end} out of bounds (file has {len(lines)} lines)"
                )
            entries.append(
                {
                    "proof": rel_proof,
                    "source": src_path.relative_to(ROOT).as_posix(),
                    "start": start,
                    "end": end,
                    "func": enclosing_func(lines, start),
                    "hash": span_hash(lines, start, end),
                }
            )
    entries.sort(key=lambda e: (e["proof"], e["source"], e["start"], e["end"]))
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write/update citations.lock.json")
    args = parser.parse_args()
    entries = collect_citations()
    if args.write:
        LOCK_FILE.write_text(json.dumps(entries, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote {len(entries)} citations to {LOCK_FILE.relative_to(ROOT)}")
        return 0
    if not LOCK_FILE.is_file():
        print(f"missing {LOCK_FILE.relative_to(ROOT)}; run with --write after auditing citations", file=sys.stderr)
        return 1
    expected = json.loads(LOCK_FILE.read_text(encoding="utf-8"))
    if entries != expected:
        exp_map = {(e["proof"], e["source"], e["start"], e["end"]): e for e in expected}
        act_map = {(e["proof"], e["source"], e["start"], e["end"]): e for e in entries}
        print("Citation drift detected between hardening/proofs/ and compiler/:", file=sys.stderr)
        for k in sorted(set(exp_map) - set(act_map)):
            print(f"  REMOVED: {k}", file=sys.stderr)
        for k in sorted(set(act_map) - set(exp_map)):
            print(f"  ADDED:   {k} -> {act_map[k]['func']} ({act_map[k]['hash']})", file=sys.stderr)
        for k in sorted(set(exp_map) & set(act_map)):
            if exp_map[k] != act_map[k]:
                print(
                    f"  CHANGED: {k}: was {exp_map[k]['func']}({exp_map[k]['hash']}), "
                    f"now {act_map[k]['func']}({act_map[k]['hash']})",
                    file=sys.stderr,
                )
        return 1
    print(f"Citation lock OK: {len(entries)} citations match {LOCK_FILE.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
