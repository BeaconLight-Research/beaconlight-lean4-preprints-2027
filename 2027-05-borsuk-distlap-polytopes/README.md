# Diameter Partitions Near Jung's Bound and Distance-Laplacian Spectra of Polytope Graphs

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ · `dru@drewgarman.dev`)
- **Date / Version:** December 2026 (v2.1)
- **Canonical Preprint Archive:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-05-borsuk-distlap-polytopes/`)
- **arXiv Categories:** `math.MG` (primary), `math.CO` (cross-list)
- **MSC2020:** `52A37`, `05C50`, `52B11`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Exact Python Verification Script:** [`verify_polytope_spectra.py`](verify_polytope_spectra.py) (verifies near-Jung certificates, explicit 4- and 6-colorings, exhaustive $\chi > 5$ lower bound for $2_{21}$, explicit integer coordinates of $2_{21}$ in $H_6 \subset \mathbb{R}^8$ and $\mathrm{srg}(27,16,10,8)$ / link $\mathrm{srg}(16,10,6,6)$, vertex constructions over $\mathbb{Z}$ and $\mathbb{Z}[\phi]$, BFS shells, $E_8$ inner-product shells $1+56+126+56+1=240$ and quotient $\mathrm{srg}(120,56,28,24)$, exact $\mathbb{Z}[x]$ characteristic polynomial factorizations, all-rank Brouwer slacks, and the Proposition 5 tree contrast)
- **Pinned Lean Toolchain & Manifest:** [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.33.1`) · [`lakefile.toml`](lakefile.toml) · [`lake-manifest.json`](lake-manifest.json) (package `borsuk_distlap_polytopes`, Mathlib rev `0df444a360eaa60ab8c11dca51a86af692955474`)
- **Lean 4.33.1 Modules** (`#print axioms` audited on 71/71 public declarations):
  - [`BorsukDistLap.lean`](BorsukDistLap.lean) (5 theorems; `0 sorry`, `0 native_decide`, standard axioms only)
  - [`BorsukPolytopesRound6.lean`](BorsukPolytopesRound6.lean) (26 theorems, 2 helper lemmas; 28 proven declarations; `0 sorry`, `0 native_decide`, standard axioms only)
  - [`BorsukGossetE7E8.lean`](BorsukGossetE7E8.lean) (29 theorems, 9 helper lemmas; 38 proven declarations; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Conditional $(d+1)$-ball covers near Jung's bound (Theorem 1):** Every bounded diameter-1 subset $K \subset \mathbb{R}^d$ whose squared circumradius $R^2$ satisfies $R^2 \ge 123/320$ ($d = 4$), $R^2 \ge 51/125$ ($d = 5$), or $R^2 \ge 17/40$ ($d = 6$) can be covered by $d + 1$ closed balls of diameter strictly less than 1.
2. **Finite polytope ball covers and antipodal partitions (Corollary 2):** Proper colorings of the minimum-Gram graphs of the 5-demicube ($R^2 = 5/16$) and Gosset polytope $2_{21}$ ($R^2 = 1/3$) yield barycenter ball covers with normalized squared radii $1/5$ and $5/24$ (both strictly below $1/4$). For the centrally symmetric vertex sets of the 24-cell, 600-cell, Gosset $3_{21}$ ($E_7$), and Gosset $4_{21}$ ($E_8$), $R^2 = 1/4$ and antipodal 2-colorings yield strict diameter partitions (with intra-part squared-distance ratios $2/3 < 1$ for $3_{21}$ and $3/4 < 1$ for $4_{21}$).
3. **Distance-Laplacian Brouwer verification (Theorem 3, Proposition 4, and Lean 4.33.1 modules):** Exact distance-Laplacian spectra and strict Brouwer inequality $U_r < W + \binom{r+2}{3}$ across all ranks for six polytope contact graphs completing the $E_6 \to E_7 \to E_8$ Gosset exceptional sequence: the 24-cell ($N = 24$, $W = 468$, unique minimum slack $244$ at $r = 8$), 5-demicube ($N = 16$, $W = 160$, unique minimum slack $75$ at $r = 5$), Schläfli polytope $2_{21}$ ($E_6$; $N = 27$, $W = 486$, tied minimum slack $282$ at $r \in \{7, 8\}$), Gosset polytope $3_{21}$ ($E_7$; $N = 56$, $W = 2352$, unique minimum slack $1624$ at $r = 12$), Gosset root polytope $4_{21}$ ($E_8$; $N = 240$, $W = 50760$, unique minimum slack $42548$ at $r = 28$), and 600-cell ($N = 120$, $W = 20100$, exact $\mathbb{Z}[\sqrt{5}]$ spectrum, unique minimum slack $14343 - 12\sqrt{5}$ at $r = 25$).

## Prior Record

- H. Jung (1901) circumradius bound $R^2 \le d / (2(d+1))$; L. R. Chalmers (2026) and A. Tolmachev (2026) on low-dimensional Borsuk bounds ($b_4 \le 6$); G. Aalipour, A. Abiad, Z. Berikkyzy, J. Cummings, J. De Silva, W. Gao, K. Heysse, L. Hogben, F. H. J. Kenter, J. C.-H. Lin, and M. Tait (*Linear Algebra Appl.* **497**, 2016) on distance spectra of graphs (including the halved-cube, Schläfli, and Gosset $3_{21}$ graphs); Y. Zhou, L. Wang, and Y. Chai (*Comput. Appl. Math.* **44**, 2025) Distance-Laplacian Brouwer conjecture; S. Huang (*AIMS Math.* **11**, 2026) sufficient order threshold $\lceil 4(D_g + 1)^3 / 9 \rceil$.

## Scope (Unconditional vs. Conditional)

- **Conditional:** Theorem 1 for arbitrary bounded diameter-1 sets in $\mathbb{R}^d$ ($d \in \{4, 5, 6\}$) is conditional on the circumradius lower bounds $R^2 \ge 123/320$, $51/125$, and $17/40$; the general Borsuk conjecture for $R^2 < r_0(d)$ remains open.
- **Unconditional:** The explicit ball covers and antipodal partitions for the six finite vertex sets and the Distance-Laplacian Brouwer verifications for the 24-cell, 5-demicube, $2_{21}$ ($E_6$), $3_{21}$ ($E_7$), $4_{21}$ ($E_8$), and 600-cell are unconditional.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean BorsukDistLap.lean
lake env lean BorsukPolytopesRound6.lean
lake env lean BorsukGossetE7E8.lean
```
