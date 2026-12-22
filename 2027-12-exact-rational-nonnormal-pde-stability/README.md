# Exact Rational Faddeev–LeVerrier and Routh–Hurwitz Certification of Non-Normal Linearized Stability

Zero-Mathlib core Lean 4.37.1 formalization (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only) and standalone `-O`-safe Python standard-library exact-rational verifier certifying non-normal linearized stability across `140` unimodularly conjugated operators (defective Jordan–shear blocks, tumor–immune cytokine cascades, and Wilson–Cowan cortical operators) with `0` false positives and `0` false negatives.

## Files
- `SimilarityInvariance.lean` — 6 kernel-verified core Lean 4 theorems certifying `2x2` unimodular similarity invariance (`tr`, `det`, `charPoly`) and Routh–Hurwitz sign positivity.
- `verify_exact_nonnormal_stability.py` — Standalone `-O`-safe `fractions.Fraction` Faddeev–LeVerrier + Routh–Hurwitz verifier (`140/140` exact certification + `3/3` negative controls).
- `main.tex` / `main.pdf` — Archival preprint manuscript.
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest.

## Quick Verification
```bash
lean -DwarningAsError=true SimilarityInvariance.lean
python3 -O verify_exact_nonnormal_stability.py
shasum -a 256 -c SHA256SUMS.txt
```
