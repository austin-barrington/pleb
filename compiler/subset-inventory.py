#!/usr/bin/env python3
# Summarize the language subset a Pleb program tree uses, from `pleb-native ast` dumps.
# Usage: subset-inventory.py DIR   (DIR holds one MODULE.ast dump per module)
# The R10 native backend maps every item reported here to an IR form or a
# runtime routine; see R10_NATIVE_SUBSET.md.
import sys, re, glob, os, collections
rows_re = re.compile(r'^(\d+) (\S+) (\d+)\.\.(\d+) \[([^\]]*)\] ?(.*)$')
kinds = collections.Counter(); text_by_kind = collections.defaultdict(collections.Counter)
methods = collections.Counter(); qualified = collections.Counter(); fields = collections.Counter()
where = collections.defaultdict(set)
for path in sorted(glob.glob(os.path.join(sys.argv[1], "*.ast"))):
    mod = os.path.basename(path)[:-4]
    nodes = {}
    for line in open(path, encoding="utf-8", errors="replace"):
        m = rows_re.match(line.rstrip("\n"))
        if not m: continue
        i = int(m.group(1)); kids = [int(x) for x in m.group(5).split(",") if x.strip()]
        nodes[i] = (m.group(2), kids, m.group(6))
    callee = set()
    for i, (k, kids, t) in nodes.items():
        if k == "call" and kids: callee.add(kids[0])
    for i, (k, kids, t) in nodes.items():
        kinds[k] += 1; where[k].add(mod)
        if k == "projection":
            if t.startswith("::"):
                base = nodes.get(kids[0], ("", [], ""))
                key = base[2] + t if base[0] == "name" else "?" + t
                qualified[("call " if i in callee else "ref ") + key] += 1
            elif i in callee: methods[t] += 1; where["method" + t].add(mod)
            else: fields["numeric" if re.fullmatch(r"\.\d+", t) else t] += 1
        elif k in ("binary", "unary", "assign", "compound-assign", "literal", "type-name") or k.startswith("decl") or k in ("case", "pattern", "arm"):
            if k == "literal":
                c = "string" if t.startswith('"') else "char" if t.startswith("'") else "bool" if t in ("true", "false") \
                    else "hex" if t.startswith("0x") else "float" if re.fullmatch(r"[\d_]+\.[\d_]+", t) else "int" if re.fullmatch(r"[\d_]+", t) else t
                text_by_kind[k][c] += 1
            else: text_by_kind[k][t] += 1
out = []
out.append("## Node kinds (%d)" % len(kinds))
for k, n in kinds.most_common(): out.append("%7d %s  [%d modules]" % (n, k, len(where[k])))
for k in sorted(text_by_kind):
    c = text_by_kind[k]
    out.append("## %s (%d distinct)" % (k, len(c)))
    out.append(", ".join("%s×%d" % (t, n) for t, n in c.most_common(400)))
out.append("## Methods (%d distinct)" % len(methods))
out.append(", ".join("%s×%d" % (t, n) for t, n in methods.most_common()))
out.append("## Field projections")
out.append(", ".join("%s×%d" % (t, n) for t, n in fields.most_common(60)))
out.append("## Qualified names (non-local modules)")
for t, n in qualified.most_common():
    out.append("%6d %s" % (n, t))
print("\n".join(out))
print()
mods = {}
for path in sorted(glob.glob(os.path.join(sys.argv[1], "*.ast"))):
    nodes = {}
    for line in open(path, encoding="utf-8", errors="replace"):
        m = rows_re.match(line.rstrip("\n"))
        if m: nodes[int(m.group(1))] = (m.group(2), [int(x) for x in m.group(5).split(",") if x.strip()], m.group(6))
    mods[os.path.basename(path)[:-4]] = nodes
funcs = set(); choices = set(); structs = set()
for nodes in mods.values():
    for k, kids, t in nodes.values():
        if k == "function": funcs.add(t)
        if k == "choice": choices.add(t)
        if k == "struct": structs.add(t)
ctor = collections.Counter(); builtin = collections.Counter(); loops = collections.Counter()
containers = collections.Counter(); ifs = collections.Counter(); unknown_callee = collections.Counter()
def txt(nodes, i): return nodes.get(i, ("", [], ""))
for mod, nodes in mods.items():
    for i, (k, kids, t) in nodes.items():
        if k == "call" and kids:
            ck, ckids, ct = txt(nodes, kids[0])
            if ck == "projection" and not ct.startswith("::"):
                bk, _, bt = txt(nodes, ckids[0])
                if bk == "name" and (bt in choices or bt in structs or bt == "opt"): ctor[bt + ct] += 1
            elif ck == "name":
                if ct not in funcs: builtin[ct] += 1
            elif ck != "projection": unknown_callee[ck] += 1
        if k == "projection" and t in (".none",):
            bk, _, bt = txt(nodes, kids[0]); ctor[bt + t] += 1
        if k == "for":
            loops["for(" + ",".join(txt(nodes, c)[0] for c in kids) + ")"] += 1
        if k == "type-arguments" and t in ("list", "map", "opt"):
            containers[t + "<" + ",".join(txt(nodes, c)[2] if txt(nodes, c)[0] == "type-name" else txt(nodes, c)[0] + ":" + txt(nodes, c)[2] for c in kids) + ">"] += 1
print("choices", sorted(choices)); print("structs", sorted(structs)); print("functions", len(funcs))
for title, c in (("constructors", ctor), ("free calls not declared as functions", builtin), ("other callee kinds", unknown_callee),
                 ("for shapes", loops), ("container types", containers)):
    print("## " + title + " (%d)" % len(c)); print(", ".join("%s×%d" % kv for kv in c.most_common(80)))
