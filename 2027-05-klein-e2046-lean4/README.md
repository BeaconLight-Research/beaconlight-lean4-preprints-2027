# Core-Lean Verification for Klein Eightfolds at Denominator 2046

- **Author:** Drew Garman (BeaconLight Research)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **arXiv Category:** `math.AG`
- **MSC2020:** `14C30`, `14J70`
- **Lean 4 Module:** [`KleinE2046Skeleton.lean`](KleinE2046Skeleton.lean) (13 theorems; core Lean only, verified on `v4.33.1` & `v4.35.0`, `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statement

For the denominator $d = 2046 = 2 \cdot 3 \cdot 11 \cdot 31$ in the Pastrana–Villaflor Hodge character table for Klein eightfolds, all four exceptional degree residues ($m \equiv 512, 896, 1016, 1022 \pmod{2046}$) share a common ten-entry projected Klein character vector $b$ (which has 10 nonzero coordinates: $+1$ at row $1$ and $-1$ at rows $511, 767, 895, 959, 991, 1007, 1015, 1019, 1021$). Let $A$ be the integer matrix of the 1,951 distinct prime-divisor standard-tuple classes over the 1,023 rows indexed by nonzero representatives $1 \le r \le 1023$. `KleinE2046Skeleton.lean` proves over the integers (`KleinE2046.multiplier_one_exact`, bridged from the dyadic checker via `checkRows_sound`) that
$$(A x)_r = b_r \quad \text{for every } r \in \mathbb{N}$$
holds with multiplier $1$ using 633 nonzero integer coefficients (max $|x_j| = 66$), alongside the factorization, primality, Euler totient ($\varphi(2046) = \varphi(1023) = 600$), `target.Nodup`, common-orbit permutation check, and target Hodge-weight identity.

## Prior Record

- M. Pastrana and R. Villaflor, *Hodge cycles of Klein hypersurfaces*, arXiv:2611.29763v1 (2026), whose denominator table for Klein eightfolds of degree $\le 10^6$ left denominators $220$ and $2046$ unresolved. See [`../2027-02-klein-e220/`](../2027-02-klein-e220/) for the companion denominator-220 manuscript.

## Scope (Unconditional vs. Conditional)

- **Unconditional (Lean kernel-verified):** The exact integer matrix identity `∀ row : Nat, rowSum witness row = targetCoord row` (`multiplier_one_exact`, with multiplier $1$ across all 1,023 rows indexed by nonzero representatives and vanishing outside), `target_nodup`, `common_orbit_len`, `common_orbit`, `target_hodge`, and all 13 theorems in `KleinE2046Skeleton.lean` are unconditional and kernel-checked in core Lean 4 (`v4.33.1` and `v4.35.0`).
- **Computationally verified outside Lean / paper-level:** The global 1,953-coset / 1,951-distinct-column collision census (exactly two collisions: $(3,341)\sim(11,93)\sim(31,33)$) and the universal Shioda Hodge test across all 1,953 standard column tuples are proved on paper and independently verified in Python.
- **Conditional / Separate (Geometric Descent):** The column generators $S_p(i)$ live on **Fermat varieties of dimensions $2, 2, 10$, and $30$** (for $p = 2, 3, 11, 31$, respectively), whereas the target character $\alpha$ lives in dimension $8$. Passing from the signed Fermat tuple identity $\alpha \sqcup N = P$ to algebraicity of the rational Klein eightfold cohomology summand — via the linear-factor-only reduction $\alpha \sqcup N \sqcup (-N) = P \sqcup (-N)$ (bypassing general standard-factor deletion), Aoki's Theorem 2-1 for the standard families, linear-factor deletion (Aoki Theorem 1-4(ii)), the Pastrana–Villaflor Fermat-cover correspondence, and rational-orbit descent — is treated separately and stated explicitly conditional on those external geometric inputs.

## Lean 4 Verification

Uses core Lean 4 only (no Mathlib dependency; sets `maxRecDepth 32768` and `maxHeartbeats 8000000`; peak RAM ~2.0–2.4 GB):

```bash
lean +leanprover/lean4:v4.33.1 KleinE2046Skeleton.lean
# Also verified on v4.35.0:
lean +leanprover/lean4:v4.35.0 KleinE2046Skeleton.lean
```

Verified theorems (13): `factorization`, `factors_prime`, `phi2046`, `phi1023`, `target_nodup`, `common_orbit_len`, `common_orbit`, `target_hodge`, `witness_shape`, `checkRows_bounds`, `checkRows_sound`, `multiplier_one`, `multiplier_one_exact`.
