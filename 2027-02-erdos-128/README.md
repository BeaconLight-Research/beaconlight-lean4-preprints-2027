# A Universal Sparse-Half Bound for Triangle-Free Graphs and Two Sharp Families

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C35` (primary), `05C30` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`Erdos128Witness.lean`](Erdos128Witness.lean) (6 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Universal sparse-half bound (Theorem 1):** For every finite simple triangle-free graph $G$ of order $n$, some subset of $\lfloor n/2 \rfloor$ vertices spans at most $\frac{2449}{100000} n^2$ edges; equivalently,
   $$\beta(G) \le \frac{2449}{100000} = 0.02449.$$
2. **Exact $1/50$ families (Theorem 2):** The conjectured sharp constant $\beta \le 1/50$ holds for every nonnegative vertex weighting of the 8-vertex Andrásfai graph $A_3$ and every mixture of two uniform pentagons with arbitrary triangle-free crossing edges.
3. **Obstructions to rounding and odd-moment relaxations (Theorems 3–4):** Exact obstructions on $K_{d,d}$ ($d \ge 2$) for fixed hyperplane-rounding schemes and on a maximum cut of $C_5$ for edge-restricted odd Gram moments.
4. **Three-colored order-five dense-branch flag-algebra certificates (Section 6.1):** Using zero-float exact rational Cholesky factorizations (`fractions.Fraction` and arbitrary-precision integers) over 1,251 three-colored 5-vertex graphs and 49 PSD blocks, the unbinned single-shot dense-branch SDP ($m \ge 3197/20000$, $q+j \le 1/25$) certifies $\beta(G) \le 123/5000 = 0.024600$ (general branch: $51/2000 = 0.025500$). Across the $5 \times 4$ $(x,m)$-binned dense-branch partition with the degree-6 $Y$-profile quadratic injected on the 7-way refinement of the critical corner box $[37/100, 81/200] \times [3197/20000, 9/50]$, all 20/20 dense-branch boxes beat $2449/100000$, and all 7/7 refined corner sub-boxes are certified at $\beta(G) \le 76/3125 = 0.024320 < 2449/100000$.

## Prior Record

- P. Erdős, R. Faudree, J. Pach, and J. Spencer (1988): $\beta(G) \le 1/25 = 0.04$ (conjectured $1/50 = 0.02$; Erdős Problem #128).
- J. Balogh, F. C. Clemen, and B. Lidický (2022): $\beta(G) \le 0.024842$ via flag algebras.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The universal bound $\beta(G) \le 2449/100000$ (covering both the general and dense branches via the 52,230-case rational interval cover), the two exact $1/50$ weighted families, the rounding/moment obstructions, and the dense-branch exact rational Cholesky flag-algebra bounds ($123/5000 = 0.024600$ unbinned; $20/20$ dense-branch boxes below $2449/100000$ with the refined corner box certified at $76/3125 = 0.024320$) are proved unconditionally. The $76/3125$ bound is specific to the dense branch; the universal bound across both branches remains $2449/100000$.
- **Open:** The conjectured universal sharp constant $1/50$ for arbitrary triangle-free graphs remains open.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean Erdos128Witness.lean
```

Verified theorems (6): `pentagon_witness`, `a3_face_witness`, `crossing_coefficient`, `two_pentagon_mixture`, `universal_comparison`, `universal_margins`.
