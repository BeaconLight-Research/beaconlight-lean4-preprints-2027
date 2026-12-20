# A Six-Point Upper Bound for the Zhou Relaxation on Cospectral Strongly Regular Graphs

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C50`, `05E30`, `15A69`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`CospectralSRG.lean`](CospectralSRG.lean) (6 theorems; core Lean, zero Mathlib; `0 sorry`, `0 native_decide`, standard axioms only; SHA-256 `0d3edbf2e86c1806946559c5977280c433b3ac2875601061d275ec838a360b94`)

## Main Theorem Statements

1. **Cospectral separation under the Zhou relaxation (Theorem 1):** Let $R$ be the $4 \times 4$ rook graph and $S$ the Shrikhande graph (both strongly regular with parameters $(16, 6, 2, 2)$ and $\operatorname{MaxCut}(R) = \operatorname{MaxCut}(S) = 32$). A weighted six-point inequality proves
   $$E(R) = Z(R) = 32 < \frac{576}{17} = Z(S),$$
   providing an explicit analytic upper certificate matching the rational witness in the companion release.
2. **Clebsch graph evaluation (Theorem 2):** For the Clebsch graph $C$ with parameters $(16, 5, 0, 2)$, an elementary weighted-star proof gives
   $$\operatorname{MaxCut}(C) = E(C) = Z(C) = 32.$$
3. **Fifteen-vertex optima and curvature separation (Proposition 3 & Theorem 4):** For the triangular graph $T(6)$ and the Kneser graph $KG(6,2)$,
   $$E(T(6)) = Z(T(6)) = \frac{75}{2}, \qquad E(KG(6,2)) < Z(KG(6,2)) = \frac{135}{4}.$$
   The $T(6)$ ceiling is attained in Euclidean space via a $1$-factorization of $K_6$ into five perfect matchings, whereas $KG(6,2)$ has a strict curvature gap proved by Ptolemy's inequality, a $3$-coloring obstruction, and compactness.

## Prior Record

- H. Zhou (2026), *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*, `arXiv:2610.34273v3` (Lemma 5.1).
- E. Anand (2026), *The Asymptotic Rank of the Five-Cycle Tensor*, `arXiv:2611.36285v1` (Theorem 2.2 citing Zhou; Theorem 2.3 citing OpenAI (2026), *Euclidean geometry in the asymptotic spectrum of tensors*, for $\mathrm{CAT}(0)$ embeddability).
- T. Foertsch, A. Lytchak, and V. Schroeder (2007), *Nonpositive curvature and the Ptolemy inequality*, IMRN Art. ID rnm100.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The exact metric-relaxation evaluations $E(R) = Z(R) = 32$, $Z(S) = 576/17$, $\operatorname{MaxCut}(C) = E(C) = Z(C) = 32$, $E(T(6)) = Z(T(6)) = 75/2$, and $E(KG(6,2)) < Z(KG(6,2)) = 135/4$ are unconditional.
- **Proof provenance:** The optimization upper bounds, the analytical PSD witness $J + 3(I - A) \succeq 0$ for $KG(6,2)$, the Euclidean $T(6)$ witness, and the $KG(6,2)$ Ptolemy obstruction are proved analytically in `main.tex`; exact copositivity of the rational witness for the Shrikhande graph $S$ is verified by the self-contained SymPy listing in `main.tex`. `CospectralSRG.lean` formalizes finite graph enumeration on the $4 \times 4$ torus and scalar arithmetic (`adjacency_squares`, `restricted_roots` over `Rat`, `multiplicities` from the dimension and trace equations, `zhou_separation` as the scalar inequality $32 < 576/17$, `triangle_gluing`, `induced_four_cycles`).
- **Open:** Whether the curvature-constrained optimum for Shrikhande satisfies $E(S) = 32$ remains open (currently $32 \le E(S) \le 169/5$).

## Lean 4.33.1 Verification

`CospectralSRG.lean` uses **core Lean 4.33.1 only** (no `Mathlib` required):

```bash
lean CospectralSRG.lean
```

Verified theorems (6): `adjacency_squares`, `restricted_roots`, `multiplicities`, `zhou_separation`, `triangle_gluing`, `induced_four_cycles`.
