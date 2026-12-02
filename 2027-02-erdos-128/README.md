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

## Prior Record

- P. Erdős, R. Faudree, J. Pach, and J. Spencer (1988): $\beta(G) \le 1/25 = 0.04$ (conjectured $1/50 = 0.02$; Erdős Problem #128).
- J. Balogh, F. C. Clemen, and B. Lidický (2022): $\beta(G) \le 0.024842$ via flag algebras.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The universal bound $\beta(G) \le 2449/100000$, the two exact $1/50$ weighted families, and the rounding/moment obstructions are proved unconditionally (combining analytical deletion/completion/cut-switch inequalities, a rational interval cover, and kernel-checked Lean 4 witnesses/margins).
- **Open:** The conjectured universal sharp constant $1/50$ for arbitrary triangle-free graphs remains open.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean Erdos128Witness.lean
```

Verified theorems (6): `pentagon_witness`, `a3_face_witness`, `crossing_coefficient`, `two_pentagon_mixture`, `universal_comparison`, `universal_margins`.
