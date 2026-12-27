#!/usr/bin/env python3
"""Differential ladder for the per-function backend (R10_NATIVE_CALLS.md, step 4a).

Usage: check-native-ladder.py COMPILER SEED [target] [name-filter]

Extracts every inline program from compiler/check-native.sh, builds it with
COMPILER's target (defaulting to the host target: linux-aarch64 or
linux-x86_64), and compares stdout, stderr and exit
status with `SEED run`, once with no arguments and once for each literal
argument list check-native.sh passes the program. Programs the seed rejects
are counted apart: the checker is not ported yet. Mismatches and build
failures are printed, and make the exit status 1.
"""
import os, platform, re, subprocess, sys, shutil, shlex, tempfile
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
compiler, seed = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
KNOWN_TARGETS = ("linux-x86_64", "linux-x86_64-calls", "linux-aarch64", "linux-aarch64-calls")
target = "linux-aarch64" if platform.machine() == "aarch64" else "linux-x86_64"
rest = sys.argv[3:]
if rest and rest[0] in KNOWN_TARGETS:
    target = rest[0]
    rest = rest[1:]
only = rest[0] if rest else None
work = tempfile.mkdtemp(prefix="pleb-ladder.")
scratch = os.path.join(work, "scratch")
os.makedirs(scratch)
script = open(os.path.join(root, "compiler/check-native.sh"), encoding="utf-8").read()
lines = script.split("\n")

# The argument lists check-native.sh runs a binary with, where they are
# literal words.
def invocations(binary):
    found = [[]]
    for m in re.finditer(r'"\$scratch/' + re.escape(binary) + r'"([^)|>\n]*)\)', script):
        text = m.group(1).strip()
        if "$" in text or "`" in text or "<" in text:
            continue
        try:
            words = shlex.split(text)
        except ValueError:
            continue
        if words not in found:
            found.append(words)
    return found

# Fixtures that check-native.sh explicitly asserts must be rejected with a
# specific diagnostic code (even when the pinned seed predates the check).
expected_rejects = {}
for m in re.finditer(r"^\s*reject_check\s+([A-Za-z0-9_-]+)\s+'?([^'\s]+)'?\s*$", script, re.MULTILINE):
    expected_rejects[m.group(1)] = re.compile(r"error (?:" + m.group(2) + r"):")
for m in re.finditer(r"for name in ([^;]+);\s*do\s+reject_check\s+\"\$name\"\s+'?([^'\s]+)'?", script):
    pattern = re.compile(r"error (?:" + m.group(2) + r"):")
    for stem in m.group(1).split():
        expected_rejects[stem] = pattern
# Also match multi-line `for name in ...; do\n    reject_check "$name" ...`
for m in re.finditer(r"for name in ([^;]+);\s*do\s*\n\s*reject_check\s+\"\$name\"\s+'?([^'\s]+)'?", script):
    pattern = re.compile(r"error (?:" + m.group(2) + r"):")
    for stem in m.group(1).split():
        expected_rejects[stem] = pattern
opener = re.compile(r'cat > "\$scratch/([^"]+)" <<\'PLEB\'')
env = dict(os.environ)
def run(cmd, cwd, timeout=30, extra=None):
    e = dict(env); e.update(extra or {})
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, timeout=timeout, env=e)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""
# The seed's `run` builds through rustc. If it cannot run a trivial program,
# every comparison would fail for that reason alone, so stop here instead.
probe = os.path.join(work, "probe.pleb")
with open(probe, "w", encoding="utf-8") as f:
    f.write('import std/io\nfunc main() err { return io::print("ok") }\n')
if run([seed, "run", probe], work, timeout=120)[:2] != (0, b"ok\n"):
    sys.exit("the seed cannot run a trivial program; is rustc on PATH?")
results = {}
runs = [0]
index = 0
i = 0
while i < len(lines):
    m = opener.search(lines[i])
    if not m:
        i += 1
        continue
    path = m.group(1)
    body = []
    i += 1
    while lines[i] != "PLEB":
        body.append(lines[i]); i += 1
    i += 1
    full = os.path.join(scratch, path)
    os.makedirs(os.path.dirname(full), exist_ok=True)
    open(full, "w", encoding="utf-8").write("\n".join(body) + "\n")
    if "func main()" not in "\n".join(body):
        continue
    index += 1
    name = "%03d-%s" % (index, path.replace("/", "_").replace(".pleb", ""))
    if only and only not in name:
        continue
    here = os.path.dirname(full)
    s_status, s_out, s_err = run([seed, "run", os.path.basename(full)], here, extra={"PLEB_PATH": ".:" + root + "/compiler"})
    binary = os.path.join(work, name)
    b_status, b_out, b_err = run([compiler, target, full, binary, "-l", here, "-l", root + "/compiler"], here, timeout=120)
    seed_rejects = s_status != 0 and b"error E" in s_err
    stem = os.path.basename(path).replace(".pleb", "")
    if stem in expected_rejects:
        diag = (b_out + b_err).decode("utf-8", "replace")
        if b_status == 1 and expected_rejects[stem].search(diag):
            results[name] = ("both-reject" if seed_rejects else "expected-reject", "")
        else:
            results[name] = ("fail", "expected reject matching %s, got status %s\n%s" % (
                expected_rejects[stem].pattern, b_status, diag[:300]))
        continue
    if b_status != 0:
        kind = "both-reject" if seed_rejects else "build-fail"
        results[name] = (kind, (b_out + b_err)[:300].decode("utf-8", "replace"))
        continue
    if seed_rejects:
        results[name] = ("seed-rejects", s_err[:200].decode("utf-8", "replace"))
        continue
    outcome = ("pass", "")
    for words in invocations(path.replace(".pleb", "")):
        s_status, s_out, s_err = run([seed, "run", os.path.basename(full)] + words, here, extra={"PLEB_PATH": ".:" + root + "/compiler"})
        n_status, n_out, n_err = run([binary] + words, here, extra={"PLEB_PATH": ".:" + root + "/compiler"})
        if (s_status, s_out, s_err) != (n_status, n_out, n_err):
            detail = "args %r status %s/%s\nseed out %r\nnative out %r\nseed err %r\nnative err %r" % (
                words, s_status, n_status, s_out[:200], n_out[:200], s_err[:200], n_err[:200])
            outcome = ("fail", detail)
            break
    runs[0] += len(invocations(path.replace(".pleb", "")))
    results[name] = outcome
counts = {}
bad = 0
for name, (kind, detail) in sorted(results.items()):
    counts[kind] = counts.get(kind, 0) + 1
    if kind in ("fail", "build-fail"):
        bad += 1
        print("%s %s\n%s" % (kind.upper(), name, detail))
print(" ".join("%s %d" % item for item in sorted(counts.items())), "runs", runs[0])
shutil.rmtree(work, ignore_errors=True)
sys.exit(1 if bad else 0)
