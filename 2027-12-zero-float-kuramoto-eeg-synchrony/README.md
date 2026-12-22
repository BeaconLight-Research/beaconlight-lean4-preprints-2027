# Zero-Float Exact-Integer Kuramoto Phase-Synchrony and Order-Invariant Multi-Channel EEG Replay

Zero-Mathlib core Lean 4.37.1 formalization (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only) and standalone `-O`-safe Python standard-library verifier certifying order-invariant integer channel summation, `isqrt` unit-circle projection bounds, and the exact $N$-channel integer Cauchy–Schwarz bound on the Kuramoto order parameter.

## Files
- `ExactIntegerSynchrony.lean` — 6 kernel-verified core Lean 4 theorems (`intSum_append`, `intSum_concat_comm`, `intSum_reverse`, `isqrt_sandwich`, `sq_sum_le_len_mul_sqSum`, `kuramoto_r2_cauchy_schwarz`).
- `verify_exact_kuramoto_replay.py` — Standalone `-O`-safe verifier (`0/1,000` integer replay drifts vs `926/1,000` `float32` drift epochs, `0` Cauchy–Schwarz violations, `1`-LSB negative control).
- `main.tex` / `main.pdf` — Archival preprint manuscript (Research Use Only).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest.

## Quick Verification
```bash
lean -DwarningAsError=true ExactIntegerSynchrony.lean
python3 -O verify_exact_kuramoto_replay.py
shasum -a 256 -c SHA256SUMS.txt
```
