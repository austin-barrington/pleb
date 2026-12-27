# Security & Soundness Policy

## Reporting a Vulnerability or Soundness Bug

Please report security vulnerabilities and compiler soundness bugs (**`S1–S8`** violations) privately via **GitHub Security Advisories**:

- https://github.com/pleblang/pleb/security/advisories/new

Do **not** open a public issue for exploitable vulnerabilities or memory-safety bypasses until a fix is available.

### What Qualifies as P0

Per [SPEC.md](SPEC.md), any counterexample to **`S1–S8`** is treated as a P0 defect and blocks releases:

- **S1:** Use-after-move, write through a shared borrow, two live `&mut` borrows, or cross-thread data race accepted by the compiler.
- **S2:** A false `law` accepted by the compiler (especially one rejected by Lean `4.34.0` certificate replay, or accepted by both).
- **S3:** Non-terminating type checking, ownership checking, or proof checking (should reject with `E203`).
- **S4:** Unchecked `err`, silent failure outside `main`, or unguarded integer/byte division by zero.
- **S5–S8:** Nondeterminism, hidden global mutable state, non-canonical `pleb fmt`, or unchecked `std/*` laws.

### Helpful Details to Include

- Minimal `.pleb` reproduction (self-contained when possible)
- Output of `pleb --version` (including `compiler hash` and `source revision`)
- Target platform (e.g., `linux-x86_64`, `linux-aarch64`, `windows-x86_64`, `macos-aarch64`, `macos-x86_64`)
- Actual vs. expected compiler/runtime behavior (or Lean replay log for `S2` reports)

## Verification Scope

- Prebuilt release archives ship with `SHA256SUMS`; `install.sh` and `install.ps1` verify checksums automatically before installing.
- Compiler soundness theorems (`77/77` in Lean `4.34.0`, `7/7` in Bend) and certificate replay run publicly in CI on `pleblang/pleb`.
- Current trust perimeter and known limitations are documented in [hardening/AUDIT.md](hardening/AUDIT.md).
