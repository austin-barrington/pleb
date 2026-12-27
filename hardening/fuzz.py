#!/usr/bin/env python3
"""Run self-hosted Pleb compiler fuzz targets concurrently and retain evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ("parse_format", "type_checker", "proof_checker")
RELEASE_SECONDS = 30 * 24 * 60 * 60
MAX_LEN = 8192
TIMEOUT = 10
TOKENS = (
    "func ", "struct ", "choice ", "type ", "const ", "law ", "proof ", "import ",
    "return ", "if ", "else ", "for ", "in ", "case ", "match ", "induct ", "cases ",
    "done", "noerr", "err", "int", "float", "bool", "byte", "str", "opt", "list",
    "map", "channel", "handle", "&mut ", "&", "spawn(", "join(", "error(",
    "==", "!=", "<=", ">=", "&&", "||", ":=", "=>", "::", "{", "}", "(", ")",
    "[", "]", "<", ">", ",", ".", ":", "+", "-", "*", "/", "%", "!", "#", "\n",
    " ", '"', "\\", "0", "1", "true", "false", "0xff", "1.5",
)
ITEM_ORDER = {
    "const": 0,
    "alias": 1,
    "type-alias": 1,
    "struct": 1,
    "choice": 1,
    "function": 2,
    "law": 3,
}


def sha256_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def run_pleb(pleb, *args, timeout=TIMEOUT):
    return subprocess.run(
        [str(pleb), *args],
        env={},
        capture_output=True,
        timeout=timeout,
        check=False,
    )


AST_LINE = re.compile(r"^(\d+) (\S+) \d+\.\.\d+ \[([^\]]*)\](?: (.*))?$")


def canonical_ast(stdout_bytes):
    text = stdout_bytes.decode("utf-8", errors="strict")
    lines = text.splitlines()
    if not lines or not lines[0].startswith("imports ") or " roots " not in lines[0]:
        raise ValueError(f"malformed ast header: {lines[:1]!r}")
    imp_part, root_part = lines[0][len("imports "):].split(" roots ", 1)
    imports = sorted(item.strip() for item in imp_part.strip("[]").split(",") if item.strip())
    roots = [int(item.strip()) for item in root_part.strip("[]").split(",") if item.strip()]
    nodes = {}
    for line in lines[1:]:
        match = AST_LINE.match(line)
        if not match:
            raise ValueError(f"malformed ast node line: {line!r}")
        nid = int(match.group(1))
        kind = match.group(2)
        kids = [int(item.strip()) for item in match.group(3).split(",") if item.strip()]
        payload = match.group(4) or ""
        nodes[nid] = (kind, payload, kids)

    def build_tree(nid):
        kind, payload, kids = nodes[nid]
        return (kind, payload, tuple(build_tree(child) for child in kids))

    items = [build_tree(root) for root in roots]
    items.sort(key=lambda item: ITEM_ORDER.get(item[0], 99))
    return (tuple(imports), tuple(items))


def load_corpus_sections(filename):
    path = ROOT / "tests" / "corpus" / filename
    if not path.is_file():
        return []
    result = []
    for section in path.read_bytes().split(b"\n=== ")[1:]:
        _, body = section.split(b"\n", 1)
        if len(body) <= MAX_LEN:
            result.append(body)
    return result


def load_seeds(target):
    seeds = []
    seed_dir = ROOT / "hardening" / "fuzz-seeds" / target
    if seed_dir.is_dir():
        for path in sorted(seed_dir.glob("*.pleb")):
            data = path.read_bytes()
            if data and len(data) <= MAX_LEN:
                seeds.append(data)
    seeds.extend(load_corpus_sections("bootstrap.pleb.txt"))
    if target == "type_checker":
        seeds.extend(load_corpus_sections("ownership.pleb.txt"))
        seeds.extend(load_corpus_sections("control-flow.pleb.txt"))
    elif target == "proof_checker":
        seeds.extend(load_corpus_sections("invalid-proofs.pleb.txt"))
    return seeds or [b"func main() err { return noerr }\n"]


def mutate(rng, corpus):
    base = rng.choice(corpus).decode("utf-8", errors="ignore")
    steps = rng.randint(1, 4)
    text = base
    for _ in range(steps):
        op = rng.randrange(6)
        if op == 0:
            # Insert a Pleb token/delimiter.
            pos = rng.randint(0, len(text))
            tok = rng.choice(TOKENS)
            text = text[:pos] + tok + text[pos:]
        elif op == 1 and text:
            # Delete a slice.
            start = rng.randrange(len(text))
            end = min(len(text), start + rng.randint(1, max(1, min(16, len(text) - start))))
            text = text[:start] + text[end:]
        elif op == 2:
            # Replace a slice with a random token.
            start = rng.randint(0, len(text))
            end = min(len(text), start + rng.randint(0, 8))
            text = text[:start] + rng.choice(TOKENS) + text[end:]
        elif op == 3 and text:
            # Duplicate or shuffle lines.
            lines = text.splitlines(keepends=True)
            if lines:
                rng.shuffle(lines)
                if rng.random() < 0.5:
                    lines.append(rng.choice(lines))
                text = "".join(lines)
        elif op == 4:
            # Splice with another corpus entry.
            other = rng.choice(corpus).decode("utf-8", errors="ignore")
            cut1 = rng.randint(0, len(text))
            cut2 = rng.randint(0, len(other))
            text = text[:cut1] + other[cut2:]
        else:
            # Mutate a single ASCII/Unicode character.
            chars = list(text)
            if chars:
                idx = rng.randrange(len(chars))
                chars[idx] = rng.choice(("0", "1", "a", "z", "_", "λ", "\t", "\r", "\n", " ", '"', "{", "}"))
                text = "".join(chars)
        if len(text.encode("utf-8")) > MAX_LEN:
            text = text.encode("utf-8")[:MAX_LEN].decode("utf-8", errors="ignore")
    return text.encode("utf-8")


def scramble_confluence(rng, formatted_bytes):
    """Permute whitespace, blank lines, import order, and top-level item order
    while preserving single-line vs multi-line blocks (FMT.md:61)."""
    text = formatted_bytes.decode("utf-8")
    lines = text.splitlines()
    imports = []
    blocks = []
    cur = []
    depth = 0
    in_header = True
    for line in lines:
        stripped = line.strip()
        if in_header and (stripped.startswith("import ") or stripped == ""):
            if stripped.startswith("import "):
                imports.append(stripped)
            continue
        in_header = False
        if stripped == "" and depth == 0:
            if cur:
                blocks.append(cur)
                cur = []
            continue
        cur.append(line)
        # Track brace depth crudely (skip if quotes contain unmatched braces by checking below).
        for ch in line:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
    if cur:
        blocks.append(cur)
    # Only scramble if brace depth returned cleanly to 0 and there are no comments or law/proof pairs.
    if depth != 0 or "#" in text or "law " in text or "proof " in text or '"' in text:
        return None
    if len(imports) < 2 and len(blocks) < 2:
        return None
    rng.shuffle(imports)
    rng.shuffle(blocks)
    # Also vary leading/trailing spaces outside strings and extra blank lines.
    out = []
    for imp in imports:
        out.append((" " * rng.randint(0, 2)) + imp)
        if rng.random() < 0.4:
            out.append("")
    if imports:
        out.extend([""] * rng.randint(1, 3))
    for blk in blocks:
        for bl in blk:
            out.append(bl + (" " * rng.randint(0, 3)))
        out.extend([""] * rng.randint(1, 2))
    return ("\n".join(out) + "\n").encode("utf-8")


def check_candidate(pleb, target, candidate, scratch, rng=None):
    scratch.write_bytes(candidate)
    if target == "parse_format":
        ast1 = run_pleb(pleb, "ast", str(scratch))
        if ast1.returncode < 0 or ast1.returncode not in (0, 1):
            return f"ast crashed with status {ast1.returncode}: {ast1.stderr!r}"
        if ast1.returncode != 0:
            return None
        try:
            tree1 = canonical_ast(ast1.stdout)
        except Exception as err:
            return f"ast parse failed: {err}\n{ast1.stdout!r}"
        fmt1 = run_pleb(pleb, "fmt", str(scratch))
        if fmt1.returncode != 0 or fmt1.stdout or fmt1.stderr:
            return f"fmt failed on parsed source (status {fmt1.returncode}): {fmt1.stdout!r} {fmt1.stderr!r}"
        formatted1 = scratch.read_bytes()
        ast2 = run_pleb(pleb, "ast", str(scratch))
        if ast2.returncode != 0:
            return f"formatted source failed to reparse (status {ast2.returncode}): {ast2.stderr!r}"
        try:
            tree2 = canonical_ast(ast2.stdout)
        except Exception as err:
            return f"reparsed ast parse failed: {err}\n{ast2.stdout!r}"
        if tree1 != tree2:
            return f"formatter changed canonical AST:\nBEFORE: {tree1!r}\nAFTER:  {tree2!r}"
        fmt2 = run_pleb(pleb, "fmt", str(scratch))
        if fmt2.returncode != 0 or fmt2.stdout or fmt2.stderr:
            return f"second fmt failed (status {fmt2.returncode}): {fmt2.stdout!r} {fmt2.stderr!r}"
        formatted2 = scratch.read_bytes()
        if formatted1 != formatted2:
            return f"formatter not idempotent:\nPASS1: {formatted1!r}\nPASS2: {formatted2!r}"
        # S7 Canonical Confluence check on valid multi-item/multi-import files.
        if rng is not None and rng.random() < 0.25:
            scrambled = scramble_confluence(rng, formatted1)
            if scrambled is not None:
                scratch.write_bytes(scrambled)
                fmt_c = run_pleb(pleb, "fmt", str(scratch))
                if fmt_c.returncode == 0 and not fmt_c.stdout and not fmt_c.stderr:
                    formatted_c = scratch.read_bytes()
                    if formatted_c != formatted1:
                        return (
                            f"formatter violated S7 canonical confluence:\n"
                            f"ORIGINAL:  {formatted1!r}\nSCRAMBLED: {scrambled!r}\nRESULT:    {formatted_c!r}"
                        )
        return None

    if target == "type_checker":
        first = run_pleb(pleb, "check", str(scratch))
        if first.returncode < 0 or first.returncode not in (0, 1) or first.stdout:
            return f"check unexpected result (status {first.returncode}): {first.stdout!r} {first.stderr!r}"
        second = run_pleb(pleb, "check", str(scratch))
        if (first.returncode, first.stdout, first.stderr) != (second.returncode, second.stdout, second.stderr):
            return (
                f"check non-deterministic:\n"
                f"FIRST:  {(first.returncode, first.stdout, first.stderr)!r}\n"
                f"SECOND: {(second.returncode, second.stdout, second.stderr)!r}"
            )
        return None

    first = run_pleb(pleb, "check", "--certificates", str(scratch))
    if first.returncode < 0 or first.returncode not in (0, 1):
        return f"check --certificates unexpected status {first.returncode}: {first.stderr!r}"
    if first.returncode != 0 and b"certificate " in first.stdout:
        return f"rejected module emitted certificate output: {first.stdout!r}"
    second = run_pleb(pleb, "check", "--certificates", str(scratch))
    if (first.returncode, first.stdout, first.stderr) != (second.returncode, second.stdout, second.stderr):
        return (
            f"check --certificates non-deterministic:\n"
            f"FIRST:  {(first.returncode, first.stdout, first.stderr)!r}\n"
            f"SECOND: {(second.returncode, second.stdout, second.stderr)!r}"
        )
    return None


def fuzz_target_worker(pleb, target, worker_dir, seconds, stop_event):
    corpus_dir = worker_dir / "corpus"
    artifacts_dir = worker_dir / "artifacts"
    corpus_dir.mkdir(parents=True)
    artifacts_dir.mkdir()
    log_path = worker_dir / "run.log"
    seeds = load_seeds(target)
    corpus = list(seeds)
    rng = random.Random(f"pleb-fuzz-{worker_dir.name}-{time.time_ns()}")
    start = time.monotonic()
    deadline = start + seconds
    executions = 0
    exit_code = 0
    seen_hashes = {hashlib.sha256(item).hexdigest() for item in corpus}

    with log_path.open("w", encoding="utf-8") as log, tempfile.TemporaryDirectory(prefix=f"pleb-fuzz-{target}-") as td:
        scratch = Path(td) / "case.pleb"
        log.write(f"target={target} initial_seeds={len(seeds)} seconds={seconds}\n")
        # First exercise every seed unmodified.
        for seed in seeds:
            if stop_event.is_set() or time.monotonic() >= deadline:
                break
            try:
                failure = check_candidate(pleb, target, seed, scratch, rng)
            except subprocess.TimeoutExpired:
                failure = f"timeout after {TIMEOUT}s"
            executions += 1
            if failure is not None:
                digest = hashlib.sha256(seed).hexdigest()[:16]
                artifact = artifacts_dir / f"crash-{digest}.pleb"
                artifact.write_bytes(seed)
                log.write(f"FAILURE seed exec={executions} artifact={artifact.name}: {failure}\n")
                exit_code = 1
                stop_event.set()
                break

        while not stop_event.is_set() and time.monotonic() < deadline:
            candidate = mutate(rng, corpus)
            try:
                failure = check_candidate(pleb, target, candidate, scratch, rng)
            except subprocess.TimeoutExpired:
                failure = f"timeout after {TIMEOUT}s"
            executions += 1
            if failure is not None:
                digest = hashlib.sha256(candidate).hexdigest()[:16]
                artifact = artifacts_dir / f"crash-{digest}.pleb"
                artifact.write_bytes(candidate)
                log.write(f"FAILURE exec={executions} artifact={artifact.name}: {failure}\n")
                exit_code = 1
                stop_event.set()
                break
            if len(corpus) < 2048 and rng.random() < 0.05:
                digest = hashlib.sha256(candidate).hexdigest()
                if digest not in seen_hashes:
                    seen_hashes.add(digest)
                    corpus.append(candidate)
                    (corpus_dir / f"{digest[:16]}.pleb").write_bytes(candidate)

        elapsed = round(time.monotonic() - start, 2)
        log.write(f"done exit={exit_code} executions={executions} corpus_size={len(corpus)} seconds={elapsed}\n")
    return {
        "exit": exit_code,
        "seconds": elapsed,
        "executions": executions,
        "corpus_size": len(corpus),
    }


def resolve_pleb(requested):
    if requested is not None:
        path = requested.resolve()
    elif os.environ.get("PLEB"):
        path = Path(os.environ["PLEB"]).resolve()
    elif found := shutil.which("pleb"):
        path = Path(found).resolve()
    else:
        raise SystemExit("pleb executable not found; pass --pleb PATH or set PLEB")
    if not path.is_file() or not os.access(path, os.X_OK):
        raise SystemExit(f"expected an executable pleb compiler at {path}")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for logs, corpora, and artifacts")
    parser.add_argument("--seconds", type=int, default=RELEASE_SECONDS)
    parser.add_argument("--jobs", type=int, default=len(TARGETS), help="total worker threads across targets")
    parser.add_argument("--pleb", type=Path, default=None, help="path to self-hosted pleb executable")
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    pleb = resolve_pleb(args.pleb)
    os.chdir(ROOT)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    clean = not subprocess.check_output(["git", "status", "--porcelain"], text=True).strip()
    started = time.time()
    stop_event = threading.Event()
    finish = {}
    worker_specs = []
    for idx in range(args.jobs):
        target = TARGETS[idx % len(TARGETS)]
        worker_specs.append((target, idx))
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = {
            f"{target}-{idx}": pool.submit(
                fuzz_target_worker, pleb, target, output / f"{target}-{idx}", args.seconds, stop_event
            )
            for target, idx in worker_specs
        }
        raw = {name: future.result() for name, future in futures.items()}
    for target in TARGETS:
        matching = [res for name, res in raw.items() if name.startswith(target + "-")]
        finish[target] = {
            "exit": int(any(r["exit"] != 0 for r in matching)),
            "seconds": max((r["seconds"] for r in matching), default=0.0),
            "executions": sum(r["executions"] for r in matching),
            "corpus_size": sum(r["corpus_size"] for r in matching),
            "workers": len(matching),
        }

    evidence = {
        "commit": revision,
        "clean_checkout": clean,
        "pleb": str(pleb),
        "pleb_sha256": sha256_file(pleb),
        "started_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(started)),
        "requested_fuzz_seconds_per_target": args.seconds,
        "targets": finish,
    }
    (output / "summary.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    return int(any(result["exit"] != 0 for result in finish.values()))


if __name__ == "__main__":
    raise SystemExit(main())
