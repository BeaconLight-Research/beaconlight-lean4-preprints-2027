# Partial Sums of Upper Laplacian Eigenvalues in Simplicial Complexes

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C50`, `05E45`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`AlanLewConj15.lean`](AlanLewConj15.lean) (12 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Universal integer face cutoff (Theorem 1):** In every dimension, Alan Lew's Conjecture 1.5 inequality holds for $k = 1$ at all family sizes and for every $k \ge 2$ whenever the number of $r$-faces satisfies
   $$m \le N(k) := k + \left\lfloor \frac{k\sqrt{k-1}}{2} \right\rfloor.$$
2. **Abstract sharpness at rank five (Theorem 2):** At $k = 5$ and $m = N(5) = 10$, equality in the signed adjacency bound occurs for a symmetric conference matrix; for every $m \ge 11$, some signed complete graph of order $m$ violates the abstract signed-matrix inequality at rank five.
3. **Bounded ridge-degree criterion:** Follows from an average-density estimate; the paper explicitly distinguishes the verified arithmetic of the reported $12/7$ cutoff from its unreproduced spectral coverage.

## Prior Record

- A. Lew (2020), *Spectral gaps, missing faces and minimal degrees*, Conjecture 1.5.
- A. M. Duval and V. Reiner (2002), *Shifted simplicial complexes are Laplacian integral*; R. Aharoni, E. Berger, and R. Meshulam (2005).

## Scope (Unconditional vs. Conditional)

- **Unconditional:** The face cutoff $m \le N(k)$ in every dimension, the conference-matrix sharpness and $m \ge 11$ violation for abstract signed adjacency matrices at $k = 5$, and the arithmetic lemmas in `AlanLewConj15.lean` are unconditional.
- **Open:** Full resolution of Lew's Conjecture 1.5 for general geometric simplicial complexes with $m > N(k)$ remains open.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean AlanLewConj15.lean
```

Verified theorems (12): `finite_ratios`, `uniform_ratio`, `cutoff_bound`, `maximal_row`, `ten_faces`, `conference`, `trace_and_row`, `equality_five`, `extension_barrier`, `ridge_charge`, `ridge_square`, `theoremC`. See also [`BeaconLight-Research/alan-lew-conjecture-1-5`](https://github.com/BeaconLight-Research/alan-lew-conjecture-1-5).
