# Diameter Partitions Near Jung's Bound and Distance-Laplacian Spectra of Polytope Graphs

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.MG` (primary), `math.CO` (cross-list)
- **MSC2020:** `52A37`, `05C50`, `52B11`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Modules:**
  - [`BorsukDistLap.lean`](BorsukDistLap.lean) (5 theorems; `0 sorry`, `0 native_decide`, standard axioms only)
  - [`BorsukPolytopesRound6.lean`](BorsukPolytopesRound6.lean) (28 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Conditional $(d+1)$-ball covers near Jung's bound (Theorem 1):** Every bounded diameter-1 subset $K \subset \mathbb{R}^d$ whose squared circumradius $R^2$ satisfies $R^2 \ge 123/320$ ($d = 4$), $R^2 \ge 51/125$ ($d = 5$), or $R^2 \ge 17/40$ ($d = 6$) can be covered by $d + 1$ closed balls of diameter strictly less than 1.
2. **Finite polytope ball covers:** Proper colorings of the minimum-Gram graphs of the 5-demicube ($R^2 = 5/16$) and Gosset polytope $2_{21}$ ($R^2 = 1/3$) yield barycenter ball covers with normalized squared radii $1/5$ and $5/24$ (both strictly below $1/4$).
3. **Distance-Laplacian Brouwer verification (Theorem 2 & `BorsukPolytopesRound6.lean`):** Exact distance-Laplacian spectra and strict Brouwer inequality $U_r < W + \binom{r+2}{3}$ across all ranks for the 24-cell ($N = 24$, $W = 468$, minimum slack $244$ at $r = 8$), 5-demicube ($N = 16$, $W = 160$), Schläfli polytope $2_{21}$ ($N = 27$, $W = 486$), and 600-cell ($N = 120$, $W = 20100$, exact $\mathbb{Z}[\sqrt{5}]$ spectrum).

## Prior Record

- H. Jung (1901) circumradius bound $R^2 \le d / (2(d+1))$; L. R. Chalmers (2003) on 4-dimensional Borsuk partitions; G. Aalipour, A. Abiad, Z. Berikkyzy, S. Butler, et al. (2016) Distance-Laplacian Brouwer conjecture.

## Scope (Unconditional vs. Conditional)

- **Conditional:** Theorem 1 for arbitrary bounded diameter-1 sets in $\mathbb{R}^d$ ($d \in \{4, 5, 6\}$) is conditional on the circumradius lower bounds $R^2 \ge 123/320$, $51/125$, and $17/40$; the general Borsuk conjecture for $R^2 < r_0(d)$ remains open.
- **Unconditional:** The explicit ball covers for the 5-demicube and $2_{21}$ and the Distance-Laplacian Brouwer verifications for the 24-cell, 5-demicube, $2_{21}$, and 600-cell are unconditional.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean BorsukDistLap.lean
lake env lean BorsukPolytopesRound6.lean
```
