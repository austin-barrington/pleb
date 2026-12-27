#!/usr/bin/env python3
"""Differential ownership oracle (Track 1C).

Generates >= 1,200 deterministic seeded Pleb programs exercising:
  - moves, reads after move, and re-initialization
  - partial tuple/struct field moves, sibling access, and whole-value re-init
  - &T / &mut T borrows, reborrows, conflict checks, and lifetime ends
  - conditional branches with joins (symmetric & asymmetric move/borrow)
  - bounded loops with moves, borrows, and reassignments

Runs each program through both:
  1. hardening/proofs/VerifyOwnershipOracle.lean (executable OwnershipFlow mirror)
  2. `pleb check`

Fails on any SOUNDNESS discrepancy (Lean oracle rejects, `pleb check` accepts).
Reports precision differences separately (Lean oracle accepts, `pleb check` rejects).

Usage:
  python3 hardening/check-ownership-oracle.py /path/to/pleb [--count 1200]
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
ORACLE_LEAN = ROOT / "hardening" / "proofs" / "VerifyOwnershipOracle.lean"


class CfgBuilder:
    def __init__(self):
        self.ops = []
        self.succs = []

    def add(self, op, succs=None):
        idx = len(self.ops)
        self.ops.append(op)
        self.succs.append(list(succs) if succs is not None else [])
        return idx

    def link(self, a, b):
        if b not in self.succs[a]:
            self.succs[a].append(b)

    def render(self, case_id):
        lines = [f"CASE {case_id}", f"NODES {len(self.ops)}"]
        for i, (op, sc) in enumerate(zip(self.ops, self.succs)):
            s = ",".join(str(x) for x in sc) if sc else "-"
            lines.append(f"OP {i} {s} {op}")
        return "\n".join(lines)


def chain_ops(b, ops, start=0):
    cur = start
    for op in ops:
        nxt = b.add(op)
        b.link(cur, nxt)
        cur = nxt
    return cur


def make_move_case(rng, idx):
    # Variables: 0=x, 1=y, 2=z (strings — non-copy move semantics)
    # 3=p (struct Pair { a: str, b: str })
    b = CfgBuilder()
    b.add("nop")
    stmts = ["x := \"hello\"", "y := \"world\""]
    ops = ["access 0 - write", "access 1 - write"]
    seq_len = rng.randint(2, 6)
    moved_x = False
    moved_y = False
    for _ in range(seq_len):
        act = rng.choice(["use_x", "use_y", "move_x", "move_y", "reinit_x", "clone_x", "swap"])
        if act == "use_x":
            stmts.append("consume(x.clone())")
            ops.append("access 0 - read")
        elif act == "use_y":
            stmts.append("consume(y.clone())")
            ops.append("access 1 - read")
        elif act == "move_x":
            stmts.append("z := x")
            stmts.append("consume(z)")
            ops.append("access 0 - move")
            moved_x = True
        elif act == "move_y":
            stmts.append("z := y")
            stmts.append("consume(z)")
            ops.append("access 1 - move")
            moved_y = True
        elif act == "reinit_x":
            stmts.append('x = "reset"')
            ops.append("access 0 - write")
            moved_x = False
        elif act == "clone_x":
            stmts.append("consume(x.clone())")
            ops.append("access 0 - read")
        elif act == "swap":
            stmts.append("consume(y)")
            ops.append("access 1 - move")
            stmts.append('y = x')
            ops.append("access 0 - move")
            ops.append("access 1 - write")
            moved_x = True
            moved_y = False
    chain_ops(b, ops)
    src = (
        "func consume(s: str) int { return s.len() }\n"
        "func main() err {\n"
        + "\n".join("    " + s for s in stmts)
        + "\n    return noerr\n}\n"
    )
    return f"move_{idx}", src, b.render(f"move_{idx}")


def make_field_case(rng, idx):
    # Variable 0 = p: Pair { a: str, b: str }
    b = CfgBuilder()
    b.add("nop")
    stmts = ['p := Pair{ a: "aa", b: "bb" }']
    ops = ["access 0 - write"]
    for _ in range(rng.randint(2, 5)):
        act = rng.choice(["move_a", "move_b", "read_a", "read_b", "write_a", "write_p", "read_p", "move_p"])
        if act == "move_a":
            stmts.append("consume(p.a)")
            ops.append("access 0 a move")
        elif act == "move_b":
            stmts.append("consume(p.b)")
            ops.append("access 0 b move")
        elif act == "read_a":
            stmts.append("consume(p.a.clone())")
            ops.append("access 0 a read")
        elif act == "read_b":
            stmts.append("consume(p.b.clone())")
            ops.append("access 0 b read")
        elif act == "write_a":
            stmts.append('p.a = "na"')
            ops.append("access 0 a write")
        elif act == "write_p":
            stmts.append('p = Pair{ a: "x", b: "y" }')
            ops.append("access 0 - write")
        elif act == "read_p":
            stmts.append("consume_p(p.clone())")
            ops.append("access 0 - read")
        elif act == "move_p":
            stmts.append("consume_p(p)")
            ops.append("access 0 - move")
    chain_ops(b, ops)
    src = (
        "struct Pair { a: str, b: str, }\n"
        "func consume(s: str) int { return s.len() }\n"
        "func consume_p(p: Pair) int { return p.a.len() + p.b.len() }\n"
        "func main() err {\n"
        + "\n".join("    " + s for s in stmts)
        + "\n    return noerr\n}\n"
    )
    return f"field_{idx}", src, b.render(f"field_{idx}")


def make_borrow_case(rng, idx):
    # Variable 0 = p: Pair { a: str, b: str }, 1 = r1, 2 = r2
    b = CfgBuilder()
    b.add("nop")
    mode = rng.choice([
        "two_mut_same",
        "two_mut_disjoint",
        "imm_then_mut",
        "two_imm",
        "mut_write_read_owner",
        "imm_write_through",
        "move_while_borrowed",
        "mut_field_disjoint_imm",
        "reborrow_mut_conflict",
        "sequential_mut",
        "tuple_alias_0_00",
        "tuple_disjoint_0_1",
        "reinit_after_borrow_ends",
        "write_through_mut_ok",
        "move_out_of_imm_borrow",
    ])
    ops = ["access 0 - write"]
    if mode == "two_mut_same":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p.a", "r2 := &mut p.a", "inspect_mut(r1)", "inspect_mut(r2)"]
        ops += ["borrow 0 a 1 mut", "borrow 0 a 2 mut", "use 1", "use 2"]
    elif mode == "two_mut_disjoint":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p.a", "r2 := &mut p.b", "inspect_mut(r1)", "inspect_mut(r2)"]
        ops += ["borrow 0 a 1 mut", "borrow 0 b 2 mut", "use 1", "use 2"]
    elif mode == "imm_then_mut":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &p.a", "r2 := &mut p.a", "inspect(r1)", "inspect_mut(r2)"]
        ops += ["borrow 0 a 1 imm", "borrow 0 a 2 mut", "use 1", "use 2"]
    elif mode == "two_imm":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &p.a", "r2 := &p.a", "inspect(r1)", "inspect(r2)"]
        ops += ["borrow 0 a 1 imm", "borrow 0 a 2 imm", "use 1", "use 2"]
    elif mode == "mut_write_read_owner":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p.a", "consume(p.a.clone())", "inspect_mut(r1)"]
        ops += ["borrow 0 a 1 mut", "access 0 a read", "use 1"]
    elif mode == "imm_write_through":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &p", "mutate_p(r1)"]
        ops += ["borrow 0 - 1 imm", "access 1 - write"]
    elif mode == "move_while_borrowed":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &p.a", "consume(p.a)", "inspect(r1)"]
        ops += ["borrow 0 a 1 imm", "access 0 a move", "use 1"]
    elif mode == "mut_field_disjoint_imm":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p.a", "r2 := &p.b", "inspect_mut(r1)", "inspect(r2)"]
        ops += ["borrow 0 a 1 mut", "borrow 0 b 2 imm", "use 1", "use 2"]
    elif mode == "reborrow_mut_conflict":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p", "r2 := &mut p.a", "mutate_p(r1)", "inspect_mut(r2)"]
        ops += ["borrow 0 - 1 mut", "borrow 0 a 2 mut", "use 1", "use 2"]
    elif mode == "sequential_mut":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p.a", "inspect_mut(r1)", "r2 := &mut p.a", "inspect_mut(r2)"]
        ops += ["borrow 0 a 1 mut", "use 1", "borrow 0 a 2 mut", "use 2"]
    elif mode == "tuple_alias_0_00":
        stmts = ['t := ("a", "b")', "r1 := &mut t.0", "r2 := &mut t.00", "inspect_mut(r1)", "inspect_mut(r2)"]
        ops += ["borrow 0 0 1 mut", "borrow 0 0 2 mut", "use 1", "use 2"]
    elif mode == "tuple_disjoint_0_1":
        stmts = ['t := ("a", "b")', "r1 := &mut t.0", "r2 := &mut t.1", "inspect_mut(r1)", "inspect_mut(r2)"]
        ops += ["borrow 0 0 1 mut", "borrow 0 1 2 mut", "use 1", "use 2"]
    elif mode == "reinit_after_borrow_ends":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &p.a", "inspect(r1)", 'p.a = "c"', "consume(p.a)"]
        ops += ["borrow 0 a 1 imm", "use 1", "access 0 a write", "access 0 a move"]
    elif mode == "write_through_mut_ok":
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &mut p", "mutate_p(r1)", "consume(p.a)"]
        ops += ["borrow 0 - 1 mut", "access 1 - write", "access 0 a move"]
    else:  # move_out_of_imm_borrow
        stmts = ['p := Pair{ a: "a", b: "b" }', "r1 := &p", "consume(r1.a)"]
        ops += ["borrow 0 - 1 imm", "access 1 a move"]

    # Optional extra randomized perturbation for variety
    if rng.random() < 0.35 and mode in ("two_mut_disjoint", "two_imm", "sequential_mut", "mut_field_disjoint_imm"):
        if rng.random() < 0.5:
            stmts.append("consume(p.a)")
            ops.append("access 0 a move")
            if rng.random() < 0.5:
                stmts.append("consume(p.a.clone())")
                ops.append("access 0 a read")
        else:
            stmts.append('p.a = "z"')
            ops.append("access 0 a write")
            stmts.append("consume(p.a.clone())")
            ops.append("access 0 a read")

    chain_ops(b, ops)
    src = (
        "struct Pair { a: str, b: str, }\n"
        "func consume(s: str) int { return s.len() }\n"
        "func inspect(s: &str) int { return s.len() }\n"
        "func inspect_mut(s: &mut str) int { return s.len() }\n"
        "func mutate_p(p: &mut Pair) int {\n    p.a = \"m\"\n    return p.a.len()\n}\n"
        "func main() err {\n"
        + "\n".join("    " + s for s in stmts)
        + "\n    return noerr\n}\n"
    )
    return f"borrow_{idx}_{mode}", src, b.render(f"borrow_{idx}_{mode}")


def make_branch_case(rng, idx):
    b = CfgBuilder()
    b.add("nop")
    n0 = chain_ops(b, ["access 0 - write"])
    then_move = rng.choice([True, False])
    else_move = rng.choice([True, False])
    else_reinit = rng.choice([True, False]) if else_move else False
    after = rng.choice(["read", "move", "write_then_read"])
    cond = "true" if rng.random() < 0.5 else "false"

    then_ops = ["access 0 - move"] if then_move else ["access 0 - read"]
    then_stmts = ["consume(x)"] if then_move else ["consume(x.clone())"]

    if else_move and else_reinit:
        else_ops = ["access 0 - move", "access 0 - write"]
        else_stmts = ["consume(x)", 'x = "back"']
    elif else_move:
        else_ops = ["access 0 - move"]
        else_stmts = ["consume(x)"]
    else:
        else_ops = ["access 0 - read"]
        else_stmts = ["consume(x.clone())"]

    t_end = chain_ops(b, then_ops, start=n0)
    e_end = chain_ops(b, else_ops, start=n0)
    join = b.add("nop")
    b.link(t_end, join)
    b.link(e_end, join)

    if after == "read":
        after_ops = ["access 0 - read"]
        after_stmts = ["consume(x.clone())"]
    elif after == "move":
        after_ops = ["access 0 - move"]
        after_stmts = ["consume(x)"]
    else:
        after_ops = ["access 0 - write", "access 0 - read"]
        after_stmts = ['x = "fresh"', "consume(x.clone())"]
    chain_ops(b, after_ops, start=join)

    src = (
        "func consume(s: str) int { return s.len() }\n"
        "func main() err {\n"
        '    x := "init"\n'
        f"    if {cond} {{\n"
        + "\n".join("        " + s for s in then_stmts)
        + "\n    } else {\n"
        + "\n".join("        " + s for s in else_stmts)
        + "\n    }\n"
        + "\n".join("    " + s for s in after_stmts)
        + "\n    return noerr\n}\n"
    )
    return f"branch_{idx}", src, b.render(f"branch_{idx}")


def make_loop_case(rng, idx):
    b = CfgBuilder()
    b.add("nop")
    init = chain_ops(b, ["access 0 - write"])
    head = b.add("nop")
    b.link(init, head)
    move_in_loop = rng.choice([True, False])
    reinit_in_loop = rng.choice([True, False])
    after_read = rng.choice([True, False])

    body_ops = []
    body_stmts = []
    if move_in_loop:
        body_ops.append("access 0 - move")
        body_stmts.append("consume(x)")
    else:
        body_ops.append("access 0 - read")
        body_stmts.append("consume(x.clone())")
    if reinit_in_loop:
        body_ops.append("access 0 - write")
        body_stmts.append('x = "again"')

    body_end = chain_ops(b, body_ops, start=head)
    b.link(body_end, head)
    exit_n = b.add("nop")
    b.link(head, exit_n)
    after_stmts = []
    if after_read:
        chain_ops(b, ["access 0 - read"], start=exit_n)
        after_stmts.append("consume(x.clone())")

    src = (
        "func consume(s: str) int { return s.len() }\n"
        "func main() err {\n"
        '    x := "start"\n'
        "    for i := 0; i < 3; i = i + 1 {\n"
        + "\n".join("        " + s for s in body_stmts)
        + "\n    }\n"
        + "\n".join("    " + s for s in after_stmts)
        + "\n    return noerr\n}\n"
    )
    return f"loop_{idx}", src, b.render(f"loop_{idx}")


def run_pleb_check(args):
    compiler, path = args
    res = subprocess.run(
        [str(compiler), "check", str(path)],
        env={"PATH": f"{Path.home() / '.local' / 'bin'}:/usr/local/bin:/usr/bin:/bin"},
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    return res.returncode == 0, res.stderr.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--count", type=int, default=1200)
    parser.add_argument("--seed", type=int, default=110011)
    parser.add_argument("--jobs", type=int, default=12)
    args = parser.parse_args()

    compiler = args.compiler.resolve()
    rng = random.Random(args.seed)
    generators = [make_move_case, make_field_case, make_borrow_case, make_branch_case, make_loop_case]
    cases = []
    for i in range(args.count):
        gen = generators[i % len(generators)]
        cases.append(gen(rng, i))

    with tempfile.TemporaryDirectory(prefix="pleb-own-oracle-") as tmp_str:
        tmp = Path(tmp_str)
        oracle_in = tmp / "cases.txt"
        oracle_in.write_text("\n".join(c[2] for c in cases) + "\n", encoding="utf-8")
        oracle_res = subprocess.run(
            ["lean", "-j", "1", "--run", str(ORACLE_LEAN), str(oracle_in)],
            env={"PATH": f"{Path.home() / '.local' / 'bin'}:/usr/local/bin:/usr/bin:/bin"},
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        if oracle_res.returncode != 0:
            print(oracle_res.stdout, file=sys.stderr)
            print(oracle_res.stderr, file=sys.stderr)
            raise SystemExit(f"Lean oracle failed with exit {oracle_res.returncode}")

        oracle_map = {}
        for line in oracle_res.stdout.splitlines():
            parts = line.split()
            if parts and parts[0] == "OK":
                oracle_map[parts[1]] = (True, "")
            elif parts and parts[0] == "ERR":
                oracle_map[parts[1]] = (False, parts[2] if len(parts) > 2 else "ERR")
        if len(oracle_map) != len(cases):
            raise SystemExit(f"Expected {len(cases)} oracle outputs, got {len(oracle_map)}")

        paths = []
        for cid, src, _ in cases:
            p = tmp / f"{cid}.pleb"
            p.write_text(src, encoding="utf-8")
            paths.append((compiler, p))

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(run_pleb_check, paths))

    soundness_bugs = []
    precision_diffs = []
    agreed_ok = 0
    agreed_err = 0
    for (cid, src, _), (pleb_ok, pleb_err) in zip(cases, results):
        lean_ok, lean_err = oracle_map[cid]
        if lean_ok and pleb_ok:
            agreed_ok += 1
        elif not lean_ok and not pleb_ok:
            agreed_err += 1
        elif not lean_ok and pleb_ok:
            soundness_bugs.append((cid, lean_err, src))
        else:
            precision_diffs.append((cid, pleb_err, src))

    print(
        f"Ownership oracle: {len(cases)} cases | agreed_ok={agreed_ok} agreed_err={agreed_err} "
        f"| precision_diffs={len(precision_diffs)} | soundness_bugs={len(soundness_bugs)}"
    )
    if precision_diffs:
        for cid, err, _ in precision_diffs[:5]:
            print(f"  [precision] {cid}: pleb rejected with: {err.splitlines()[0] if err else '?'}")
    if soundness_bugs:
        for cid, lerr, src in soundness_bugs[:5]:
            print(f"  [SOUNDNESS BUG] {cid}: Lean rejected ({lerr}), pleb accepted!\n{src}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
