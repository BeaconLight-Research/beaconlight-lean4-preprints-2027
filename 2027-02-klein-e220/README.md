# The Denominator 220 in the Hodge Character Test for Klein Eightfolds

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.AG`
- **MSC2020:** `14C30`, `14J70`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`Challenge/Basic.lean`](Challenge/Basic.lean) (17 theorems; core Lean only, `0 sorry`, `0 native_decide`, `0` custom axioms)

## Main Theorem Statement

Let $\alpha_{220}(1 - m)$ denote the exceptional Hodge character of the Klein eightfold of degree $m$ in the Pastrana–Villaflor denominator table. An explicit integral linear identity reduces all four degree residue classes $m \equiv 30, 130, 150, 190 \pmod{220}$ to the single character
$$b = (19, 29, 39, 55, 79, 109)$$
on the degree-110 Fermat fourfold $X_{110}^4$. If $b$ is algebraic on $X_{110}^4$, then $\alpha_{220}(1 - m)$ is algebraic for all four residue classes.

## Prior Record

- M. Pastrana and R. Villaflor, *Hodge cycles of Klein hypersurfaces*, arXiv:2611.29763v1 (2026), whose denominator table for Klein eightfolds of degree $\le 10^6$ left denominators $d = 220$ and $d = 2046$ unresolved.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The integral coefficient identity, Euler totient and Hodge-weight checks, and reduction across all four residue classes hold unconditionally and are kernel-checked in `Challenge/Basic.lean`.
- **Conditional:** The geometric conclusion (algebraicity of $\alpha_{220}(1-m)$) is conditional on the algebraicity of the degree-110 Fermat fourfold character $b = (19, 29, 39, 55, 79, 109)$. The denominator-2046 case is treated separately in [`../2027-05-klein-e2046-lean4/`](../2027-05-klein-e2046-lean4/).

## Lean 4.33.1 Verification

Uses core Lean 4.33.1 only (no Mathlib dependency):

```bash
lean Challenge/Basic.lean
```
