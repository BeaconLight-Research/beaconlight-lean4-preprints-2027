# *Written on the Wall II* — Standalone Core Lean 4.27.0 Formalizations (`0 sorry`)

Pinned toolchain: `leanprover/lean4:v4.27.0` (`lean-toolchain`), zero external library dependencies (`0 sorry`, `0 admit`, `0 native_decide`, standard kernel axioms only):

- `GraphConjecture58Proof.lean` (3 theorems): Minimum 26-vertex counterexample (`C_4 + K_22`) exclusions for Conjecture `#58` and traceable-graph reduction for `#40`.
- `GraphConjecture133Proof.lean` (9 theorems): Geodesic-locking arithmetic reduction and genuine 7-vertex connected ordinary-`C_4`-free witness `c5PendantsAdj` (`C_5` `0-1-2-3-4-0` + pendant leaves `(1,5)` and `(0,6)`), kernel-verified to have exact `radius = 2` (`witness_radius_le_two`, `witness_radius_ge_two`) and exact maximum induced path order `5 = 2 + 3` (`witness_induced_p5`, `witness_no_induced_p6`).
- `UniversalSpectrumTools.lean` (4 theorems): Self-contained integer Cauchy–Schwarz spectral flatness and universal Welch bound algebraic lemmas.

## Standalone Replay

```bash
lean GraphConjecture58Proof.lean
lean GraphConjecture133Proof.lean
lean UniversalSpectrumTools.lean
```
