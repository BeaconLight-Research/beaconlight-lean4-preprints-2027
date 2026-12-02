# A Six-Point Upper Bound for the Zhou Relaxation on Cospectral Strongly Regular Graphs

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C50`, `05E30`, `15A69`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`CospectralSRG.lean`](CospectralSRG.lean) (6 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Cospectral separation under the Zhou relaxation (Theorem 1):** Let $R$ be the $4 \times 4$ rook graph and $S$ the Shrikhande graph (both strongly regular with parameters $(16, 6, 2, 2)$ and $\operatorname{MaxCut}(R) = \operatorname{MaxCut}(S) = 32$). A weighted six-point inequality proves
   $$E(R) = Z(R) = 32 < \frac{576}{17} = Z(S),$$
   matching the rational lower witness for $Z(S)$.
2. **Clebsch graph evaluation (Theorem 2):** For the Clebsch graph $C$ with parameters $(16, 5, 0, 2)$,
   $$\operatorname{MaxCut}(C) = E(C) = Z(C) = 32.$$

## Prior Record

- H. Zhou (2025), *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Matrices*; E. Anand (2025), *The Asymptotic Rank of the Five-Cycle Tensor*.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The exact evaluations $E(R) = Z(R) = 32$, $Z(S) = 576/17$, and $\operatorname{MaxCut}(C) = E(C) = Z(C) = 32$, together with all spectral/structural identities in `CospectralSRG.lean`, are unconditional.
- **Open:** Whether the curvature-constrained optimum satisfies $E(S) = 32$ remains open.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean CospectralSRG.lean
```

Verified theorems (6): `adjacency_squares`, `restricted_roots`, `multiplicities`, `zhou_separation`, `triangle_gluing`, `induced_four_cycles`.
