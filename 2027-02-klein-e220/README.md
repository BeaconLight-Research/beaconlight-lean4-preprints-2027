# The Denominator 220 in the Hodge Character Test for Klein Eightfolds

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Category:** `math.AG`
- **MSC2020:** `14C30`, `14J70`, `68V20`
- **Repository:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-02-klein-e220/`, commit `83fc8af8d93df772aee0929e43ec7c97ebaadecf`)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`Challenge/Basic.lean`](Challenge/Basic.lean) (17/17 theorems; core Lean 4.33.1 only, zero external packages, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)
- **Pinned Build Files:** [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.33.1`), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`LEAN_AXIOMS.txt`](LEAN_AXIOMS.txt)

## Main Theorem Statement

Let $\alpha_{220}(1 - m)$ denote the exceptional Hodge character of the Klein eightfold $Y_m^8$ of degree $m$ in the Pastrana–Villaflor denominator table (`arXiv:2611.29763v1`, Theorem 0.4 and Corollary 0.5). An explicit signed integral coefficient identity in $R_{220}$ reduces all four degree residue classes $m \equiv 30, 130, 150, 190 \pmod{220}$ to the single character
$$b = (19, 29, 39, 55, 79, 109)$$
on the degree-110 Fermat fourfold $X_{110}^4$ (corresponding to the reduced representative of $\xi_{55}$ in Miranda–Movasati–Rufino–Villaflor, `arXiv:2609.27301v2`, Table 4). If $b$ is algebraic on $X_{110}^4$, then $\alpha_{220}(1 - m)$ is algebraic for all four residue classes (via Propositions 3.2, 3.4, 3.5, 3.6, 3.7, and 3.8 of `arXiv:2609.27301v2`).

## Prior Context

- M. Pastrana and R. Villaflor, *Hodge cycles of Klein hypersurfaces*, `arXiv:2611.29763v1` (2026) — Theorem 0.4, Remark 2.1, Corollary 0.5, and Section 4 (leaving $e = 220$ and $e = 2046$ unresolved for $m \le 10^6$).
- M. Miranda, H. Movasati, L. Rufino, and R. Villaflor, *Lengths of Hodge characters in Fermat varieties*, `arXiv:2609.27301v2` (2026) — Propositions 3.2, 3.4–3.8, Theorem 4.1, Propositions 4.2–4.3, and Table 4.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The integral coefficient identity in $R_{220}$, Euler totient and unit-reduction checks, Shioda Hodge-weight checks, and reduction across all four residue classes hold unconditionally and are kernel-checked in `Challenge/Basic.lean` (core Lean 4.33.1).
- **Conditional:** The geometric conclusion (algebraicity of $\alpha_{220}(1-m)$) is explicitly conditional on the algebraicity of the degree-110 Fermat fourfold character $b = (19, 29, 39, 55, 79, 109)$. The denominator-2046 case is treated separately in [`../2027-05-klein-e2046-lean4/`](../2027-05-klein-e2046-lean4/).

## Lean 4.33.1 Verification and Complete 17/17 Axiom Audit

Uses core Lean 4.33.1 only (no Mathlib dependency):

```bash
lean Challenge/Basic.lean
```

Verified on `leanprover/lean4:v4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`):
- **16/17 theorems** (`phi110`, `phi220`, `xi55_len`, `xi55_sum`, `xi55_hodge`, `xi55lift_hodge`, `units_reduce`, `alpha0_hodge_31`, `alpha0_hodge_71`, `alpha0_hodge_91`, `alpha0_hodge_191`, `g_of_m`, `id31`, `id71`, `id91`, `id191`) depend on **no axioms at all**.
- **1/17 theorem** (`div110_220`) depends solely on `[propext]`.

See [`LEAN_AXIOMS.txt`](LEAN_AXIOMS.txt) for the full 17-line `#print axioms` output.
