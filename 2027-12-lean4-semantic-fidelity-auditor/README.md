# Zero-Dependency Semantic-Fidelity and Escape Auditing for Machine-Checked Lean 4 Proof Corpora

Zero-Mathlib core Lean 4.37.1 verdict-soundness witness (`AuditSelfCheck.lean`, `0 sorry`, `0 admit`, `0 native_decide`, standard axioms only) paired with `beaconlight_audit.py` and `-O`-safe `verify_semantic_audit.py` (`8/8` positive + planted negative controls PASS) reporting an empirical audit of `915` machine-checked Lean 4 theorems and lemmas (`0` hard escapes, `0` High smells).

## Files
- `AuditSelfCheck.lean` — 3 kernel-verified core Lean 4 theorems certifying escape/smell verdict monotonicity (`escape_forces_fail`, `high_smell_forces_fail`, `pass_iff_all_zero`).
- `beaconlight_audit.py` — Zero-dependency `-O`-safe Lean 4 semantic-fidelity & escape auditor.
- `verify_semantic_audit.py` — Standalone `-O`-safe verifier (`8/8` positive + planted negative controls + live self-audit).
- `main.tex` / `main.pdf` — Archival preprint manuscript.
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest.

## Quick Verification
```bash
lean -DwarningAsError=true AuditSelfCheck.lean
python3 -O verify_semantic_audit.py
shasum -a 256 -c SHA256SUMS.txt
```
