# Core-Lean Verification for Klein Eightfolds at Denominator 2046

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.AG`
- **MSC2020:** `14C30`, `14J70`
- **Lean 4.33.1 Module:** [`KleinE2046Skeleton.lean`](KleinE2046Skeleton.lean) (8 theorems; core Lean only, `0 sorry`, `0 native_decide`, `0` custom axioms)

## Main Theorem Statement

For the denominator $d = 2046 = 2 \cdot 3 \cdot 11 \cdot 31$ in the Pastrana–Villaflor Hodge character table for Klein eightfolds, all four exceptional degree residues share a common ten-entry projected Klein character vector $b$. Let $A$ be the integer matrix of the 1,951 distinct prime-divisor standard-tuple classes over the 1,023 non-zero projected coordinates. `KleinE2046Skeleton.lean` verifies over the integers that
$$A x = b$$
holds with multiplier $1$ using 633 nonzero integer coefficients, alongside the factorization, primality, Euler totient ($\varphi(2046) = \varphi(1023) = 600$), common-orbit, and Hodge-weight identities.

## Prior Record

- M. Pastrana and R. Villaflor, *Hodge cycles of Klein hypersurfaces*, arXiv:2611.29763v1 (2026), whose denominator table for Klein eightfolds of degree $\le 10^6$ left denominators $220$ and $2046$ unresolved. See [`../2027-02-klein-e220/`](../2027-02-klein-e220/) for the companion denominator-220 manuscript.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The finite integer-matrix identity $Ax = b$ (with multiplier 1 across all 1,023 coordinates) and all eight theorems in `KleinE2046Skeleton.lean` are unconditional and kernel-checked in core Lean 4.33.1.
- **Separate / Open:** Establishing the geometric algebraicity of the column generators in the Klein eightfold cohomology ring is treated separately from this finite arithmetic certificate.

## Lean 4.33.1 Verification

Uses core Lean 4.33.1 only (no Mathlib dependency):

```bash
lean KleinE2046Skeleton.lean
```

Verified theorems (8): `factorization`, `factors_prime`, `phi2046`, `phi1023`, `common_orbit`, `target_hodge`, `witness_shape`, `multiplier_one`.
