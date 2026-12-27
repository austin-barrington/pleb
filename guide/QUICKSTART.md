# Quickstart

Get from zero to a compiled Pleb binary, a proved `law`, and a Lean `4.34.0` certificate in under five minutes.

---

## 1. Install Pleb

**Linux & macOS:**
```sh
curl -fsSL https://raw.githubusercontent.com/pleblang/pleb/main/install.sh | sh
```

**Windows (PowerShell):**
```powershell
irm https://raw.githubusercontent.com/pleblang/pleb/main/install.ps1 | iex
```

Verify the installation:

```sh
pleb --version
```

Both installers automatically resolve the latest published release (including pre-releases) and verify `SHA256SUMS` before installing. Manual archives are available on [GitHub Releases](https://github.com/pleblang/pleb/releases).

---

## 2. Create Your First Project

Scaffold a new project — add `--ai` (and optionally `--claude`) to include `AGENTS.md` / `CLAUDE.md` pointing coding agents at `/llm/lang-brief.md` and the law-first workflow:

```sh
pleb init --ai hello-pleb
cd hello-pleb
```

---

## 3. Write a Function, State a Law, and Prove It

Replace `main.pleb` with:

```pleb
import std/io

func clamp_nonneg(x: int) int {
    if x < 0 { return 0 }
    return x
}

law clamp_nonneg_ge_zero(x: int) {
    clamp_nonneg(x) >= 0
}

func test_clamp() err {
    if clamp_nonneg(-5) != 0 { return error("expected 0") }
    if clamp_nonneg(12) != 12 { return error("expected 12") }
    return noerr
}

func main() err {
    return io::print("clamp(-5)=" + clamp_nonneg(-5).to_str())
}
```

Run tests and laws together, then run and compile:

```sh
pleb test main.pleb
# PROVED  clamp_nonneg_ge_zero
# PASS  test_clamp
# 1 laws proved, 1 passed, 0 failed

pleb run main.pleb
# clamp(-5)=0

pleb build -O2 main.pleb -o hello
./hello
```

---

## 4. Handle Errors Explicitly (`S4`)

Every fallible function returns `(value, err)` or `err`. The compiler rejects unchecked errors (`E005`) and unguarded integer division (`E014`):

```pleb
import std/io

func safe_div(a: int, b: int) (int, err) {
    if b == 0 { return 0, error("division by zero") }
    return a / b, noerr
}

func main() err {
    q, e := safe_div(42, 6)
    if e != noerr { return e }
    return io::print("42 / 6 = " + q.to_str())
}
```

---

## 5. Format, Check JSON Diagnostics & Export Docs

```sh
pleb fmt main.pleb                     # canonical formatting (S7)
pleb check --lint main.pleb            # ownership, types, laws, lint (W101–W105)
pleb check --format json main.pleb     # structured diagnostics for editors & agents
pleb test --format json main.pleb      # structured law & test results
pleb doc --format json main.pleb       # extract # doc comments, signatures, and laws
```

---

## 6. Editor Support & AI Tools

- **VS Code / Cursor / OpenVSX:** [`pleblang/pleb-vscode`](https://github.com/pleblang/pleb-vscode) (launches built-in `pleb lsp` with diagnostics, hover, go-to-definition, format-on-save, quick-fixes, and `pleb test` CodeLens)
- **Tree-sitter Grammar:** [`pleblang/tree-sitter-pleb`](https://github.com/pleblang/tree-sitter-pleb) (`highlights.scm`, `locals.scm`, `folds.scm`)
- **MCP Server & Agent Skill:** [`pleblang/pleb-mcp`](https://github.com/pleblang/pleb-mcp) (`pleb_check`, `pleb_test`, `pleb_fmt`, `pleb_doc`, `pleb_build`)
- **Interactive Playground:** [`pleblang/pleb-playground`](https://github.com/pleblang/pleb-playground)

---

## 7. Next Steps

- **Runnable Examples & Lean Replay:** [`pleblang/pleb-examples`](https://github.com/pleblang/pleb-examples) — 6 progressive tracks including `pleb check --certificates` replayed in **Lean `4.34.0`**, ownership before/after pairs, CLI JSON tool, worker pool, and a `FROM scratch` HTTP server.
- **Language Guide:** [guide/GUIDE.md](GUIDE.md)
- **Laws & Proofs Guide:** [guide/LAWS.md](LAWS.md)
- **Standard Library Portal:** `/pkg/` (56 bundled modules, 317 Lean-replayed laws)
- **LLM Brief (`<= 1,500` tokens):** `/llm/lang-brief.md`
