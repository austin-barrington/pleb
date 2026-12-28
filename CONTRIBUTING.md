# Contributing to Pleb

Thank you for contributing to Pleb. `pleblang/pleb` is the primary source of truth for the compiler, standard library, documentation, and formal verification suites.

## Getting Started

1. Clone the repository and install a prebuilt `pleb` binary (used to bootstrap your changes):

   ```sh
   git clone https://github.com/pleblang/pleb.git
   cd pleb
   curl -fsSL https://raw.githubusercontent.com/pleblang/pleb/main/install.sh | sh
   ```

2. Windows users can install with PowerShell:

   ```powershell
   irm https://raw.githubusercontent.com/pleblang/pleb/main/install.ps1 | iex
   ```

## Core Contract (`S1–S8`)

Every change must preserve the formal guarantees documented in [SPEC.md](SPEC.md):

- **S1** — Ownership and borrowing soundness (no use-after-move, no aliasing `&mut`, no data races)
- **S2** — Proof soundness (accepted laws replay cleanly in Lean `4.34.0`)
- **S3** — Decidable checking (bounded loops, no recursion, `hardening/check-s3-budgets.py` green)
- **S4** — Total `err` channel (no silent failures, no unchecked division)
- **S5** — Determinism
- **S6** — No hidden global mutable state
- **S7** — Canonical formatting (`pleb fmt`)
- **S8** — Standard library laws always checked (`pleb check --std`)

Any regression in `S1–S8` is a P0 bug and blocks release.

## Building & Running Checks Locally

Format your changes with the canonical formatter:

```sh
pleb fmt <changed-files.pleb>
```

Rebuild the compiler and verify byte-identical self-hosting (`Stage 2 == Stage 3`):

```sh
mkdir -p /tmp/pleb-s1 /tmp/pleb-s2 /tmp/pleb-s3
cp -R compiler std /tmp/pleb-s1/
cp -R compiler std /tmp/pleb-s2/
cp -R compiler std /tmp/pleb-s3/
(cd /tmp/pleb-s1 && pleb linux-x86_64 compiler/main_linux.pleb /tmp/pleb-s1-bin)
(cd /tmp/pleb-s2 && /usr/bin/env -i /tmp/pleb-s1-bin linux-x86_64 compiler/main_linux.pleb pleb)
(cd /tmp/pleb-s3 && /usr/bin/env -i /tmp/pleb-s2/pleb linux-x86_64 compiler/main_linux.pleb pleb)
cmp /tmp/pleb-s2/pleb /tmp/pleb-s3/pleb
```

Run the relevant verification scripts with `/tmp/pleb-s2/pleb`:

```sh
/tmp/pleb-s2/pleb check --std
python3 compiler/runtime/embed.py --check
python3 hardening/check-citations.py
python3 hardening/check-s3-budgets.py
python3 compiler/check-conformance.py /tmp/pleb-s2/pleb
python3 compiler/check-errors-matrix.py /tmp/pleb-s2/pleb
python3 scripts/check-fmt.py /tmp/pleb-s2/pleb
python3 scripts/check-stdlib.py /tmp/pleb-s2/pleb
python3 scripts/check-docs.py /tmp/pleb-s2/pleb
```

If you modify `compiler/ownership.pleb`, `compiler/proofs.pleb`, `compiler/ir.pleb`, or `compiler/runtime/*.pleb`, also update the Lean `4.34.0` / Bend proof models and `hardening/citations.lock.json` as needed and verify certificate replay:

```sh
python3 hardening/emit-certificates.py /tmp/pleb-s2/pleb /tmp/pleb-certs
hardening/replay-certificates.sh /tmp/pleb-certs
```

## Documentation Style

- Keep `README.md`, `guide/`, and `docs-site/generate.py` self-contained: describe Pleb directly on its own terms without prose comparisons to other programming languages (objective measured cross-language benchmark baselines in `docs/BENCHMARKS.md` and external proof-checking references to Lean `4.34.0` and Bend are expected).
- Every ```` ```pleb ```` code fence in `guide/GUIDE.md`, `guide/LAWS.md`, and `/llm/lang-brief.md` is compiled by `scripts/check-docs.py`.
- Keep `/llm/lang-brief.md` within the `<= 1,500` token budget and `/llm/std-index.md` within `<= 800` tokens.

## Pull Requests

- Keep PRs focused and include regression tests (or a `law` / `proof`) for behavior changes.
- Ensure CI (`bootstrap-and-test`, `lean-and-bend-proofs`, `certificate-replay`, and Docs `build`) passes before merge.
- For design discussions and larger proposals, start a thread in [GitHub Discussions](https://github.com/pleblang/pleb/discussions).
