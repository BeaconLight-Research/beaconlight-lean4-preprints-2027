# A Universal Sparse-Half Bound for Triangle-Free Graphs and Two Sharp Families

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C35` (primary), `05C30` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Python Verifiers (Python $\ge 3.10$):**
  - [`verifier/verify_487_20000_and_dense_76.py`](verifier/verify_487_20000_and_dense_76.py) (standalone pure-stdlib `python3 -O -I -S` reproduction of the dense $76/3125$ deletion proof and $487/20000$ partition + Cholesky bundle check)
  - [`verifier/hard_certificate_v2.py`](verifier/hard_certificate_v2.py) (`verifier/certificate.py`, `verifier/audit.py`) (standalone elementary $2449/100000$ rational cover)
  - [`verifier/verify_round9_universal_487_20000_from_disk.py`](verifier/verify_round9_universal_487_20000_from_disk.py) (full flag-algebra contraction replay against `verifier/round9_universal_487_20000_exact_certs.pkl.gz`, $38.2\,\mathrm{MiB}$)
- **Lean 4.36.0 Module:** [`Erdos128Witness.lean`](Erdos128Witness.lean) (15 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Universal sparse-half bound (Theorem 1, computer-assisted):** For every finite simple triangle-free graph $G$ of order $n$, some subset of $\lfloor n/2 \rfloor$ vertices spans at most $\frac{487}{20000} n^2$ edges; equivalently,
   $$\beta(G) \le \frac{487}{20000} = 0.024350.$$
   - **Hybrid universal proof (Section 6.2):** At $T = 487/20000$ with conservative max-degree cap $D = 1473/4000 = 0.368250$ ($P(D) = 779187/32000000 = 0.02434959375 < 487/20000$, exact margin $13/32000000 = 4.0625 \times 10^{-7}$, $2M = 3197/10000 > 8T$, $4T(2/3)^2 = 487/11250 > 2/47$), the dense branch ($m \ge 3197/20000$, $q+j \le 1/25$) is closed across `65/65` leaves (`0` survivors), and the general branch ($m \le 3197/20000$, $q+j \le 2/47$, $x \in [1/3, 1/2]$) is partitioned into `1,400` leaves across `64` slices (`838` elementary kills + `562/562` surviving leaves closed across $[0, 410/10000] \cup [410/10000, 418/10000] \cup [418/10000, 2/47]$ by `781` elementary offset-moment kills and `905/905` exact rational Cholesky certificates in the three-colored order-five flag algebra, with `49` flag types / `76` $\operatorname{Aut}(\sigma)$-reduced solver blocks reassembled into `49` flag-type PSD matrices $Q_t$). Independent `python3 -O` (`__debug__=False`, explicit `ArithmeticError` checks in the core verifier and certificate routines) disk re-verification of `verifier/round9_universal_487_20000_exact_certs.pkl.gz` ($38.2\,\mathrm{MiB}$, `40,073,030` bytes; SHA-256 `da3bba3d5c7fc222250157f0c263e8b6b611c77384eeb2aaa39a50115b51ee48`) via float-generated constraint tables snapped to exact rationals (verified within $8.9 \times 10^{-15}$ of exact grid denominators) + pure `Fraction`/`int` Cholesky verification checks all `1,251` graphs and `49` flag-type PSD blocks per certificate (`2,202.40s` wall-clock on 3 cores) with worst dual residual `-2.168990e-10 < 0` and minimum Cholesky diagonal `2601^2 / 10^16 = 6.765201e-10 > 0`.
   - **Standalone elementary rational cover (Section 3):** Without semidefinite programming, `verifier/hard_certificate_v2.py` certifies $\beta(G) \le 2449/100000 = 0.024490$ across `65` dense and `52,165` general cases.
   - **Elementary dense-branch bound (Section 3.6):** Using only the cut budget $q+j \le 1/25$ (covering the entire dense branch $m \ge 3197/20000$), the deletion lemma independently proves $\beta(G) \le 76/3125 = 0.024320$ (`39` budget intervals and `25` strictly positive quadratic minima on $[1/3, 1/2]$, smallest minimum `10555869694468174/12551429450595703125 > 0`, plus $9/400 < 76/3125$ on $x \le 1/3$), reproduced by `verifier/verify_487_20000_and_dense_76.py` and cross-checked by the seven-way corner-box SDP table (Section 6.3).
2. **Exact $1/50$ families (Theorem 2):** The conjectured sharp constant $\beta \le 1/50$ holds for every nonnegative vertex weighting of the 8-vertex Andrásfai graph $A_3$ (`5,040` chains) and every mixture of two uniform pentagons with arbitrary triangle-free crossing edges (`25,531` relations).
3. **Obstructions to rounding and odd-moment relaxations (Section 5):** Exact obstructions on $K_{d,d}$ ($d \ge 2$) for fixed hyperplane-rounding schemes (`thm:hyperplane`) and on a maximum cut of $C_5$ for edge-restricted odd Gram moments (`thm:gram`).

## Prior Record and External Inputs

- **P. Erdős (1976, *Congr. Numer.* XV, 169–192):** conjectured $\beta(G) \le 1/50 = 0.02$ (Erdős Problem #128).
- **P. Erdős, R. Faudree, J. Pach, and J. Spencer (1988, *J. Combin. Theory Ser. B* 45, 86–98):** related make-bipartite ($n^2/25$) conjecture and bounds.
- **M. Krivelevich (1995, *J. Combin. Theory Ser. B* 63, 245–260)** and **P. Keevash and B. Sudakov (2006, *J. Combin. Theory Ser. B* 96, 614–620):** earlier progress on edge distributions and sparse halves in triangle-free graphs.
- **A. A. Razborov (2022, *Sb. Math.* 213, 109–128):** published universal sparse-half bound $\beta(G) \le 27/1024 \approx 0.026367$.
- **External inputs used in Theorem 1:**
  1. **J. Balogh, F. C. Clemen, and B. Lidický (2021, `arXiv:2103.14179`, Theorem 2):** maximum-cut / make-bipartite budgets $q+j \le 2/47$ in general and $q+j \le 1/25$ for edge density $m \ge 3197/20000$ (their paper also reports a sparse-half bound of $0.024842$, which our $487/20000 = 0.024350$ beats by $492 \times 10^{-6}$).
  2. **pma1999 (`[Completion]`):** independent-set completion extension of Razborov (2022, Sec. 4.5), archived in the unrefereed repository [`pma1999/erdos-128-sparse-halves`](https://github.com/pma1999/erdos-128-sparse-halves/tree/2193a4a06a4ec288a53ae986cdca5c1082abf1bb) (pinned at commit `2193a4a06a4ec288a53ae986cdca5c1082abf1bb`; self-contained proof reproduced in Lemma 1 of `main.tex`).

## Scope (Computer-Assisted vs. Open)

- **Proved (computer-assisted, using the external inputs above):** The universal bound $\beta(G) \le 487/20000 = 0.024350$ (hybrid cover + 905 exact rational Cholesky certificates, verified under `python3 -O` from float-generated constraint tables snapped to exact rationals within $8.9 \times 10^{-15}$ of exact grid denominators + pure `Fraction`/`int` Cholesky verification), the standalone elementary bound $\beta(G) \le 2449/100000 = 0.024490$ (`52,230` cases), the dense-branch bound $\beta(G) \le 76/3125 = 0.024320$ (for $q+j \le 1/25$), the two exact $1/50$ weighted families, and the rounding/moment obstructions.
- **Open:** The conjectured universal sharp constant $1/50$ for arbitrary triangle-free graphs remains open.

## Verification Commands

### Python $\ge 3.10$ (tested on Python 3.12+, pure standard library)

```bash
cd verifier
python3 -O -I -S verify_487_20000_and_dense_76.py
python3 -O -I -S hard_certificate_v2.py
python3 -O -I -S hard_certificate_v2.py --mutate
```

- `verify_487_20000_and_dense_76.py` exits `0` ($\approx 10\text{s}$), reproducing the $76/3125$ dense-branch deletion proof (`39` budget + `25` deletion kills, exact minimum `10555869694468174/12551429450595703125`), the `65/65` dense and `1,400`-leaf (`838` elem + `562/562` SDP) general partition at $487/20000$, and the exact integer-Cholesky positive-definiteness of all `905` certificates (`49` PSD blocks each, $\min D_t = 2601^2 / 10^{16}$).
- `hard_certificate_v2.py` exits `0` (`65` dense + `52,165` general cases at $2449/100000$); `--mutate` exits `1` at $(x, j, Z) = (51/125, 179/5000, 241/500)$.

### Full Flag-Algebra Contraction Replay (Python $\ge 3.10$ + `numpy` only; no `cvxpy`/`scipy` needed)

```bash
cd verifier
python3 -O verify_round9_universal_487_20000_from_disk.py --workers 6
```

- Self-contained clean-checkout replay against `round9_universal_487_20000_exact_certs.pkl.gz` (SHA-256 `da3bba3d5c7fc222250157f0c263e8b6b611c77384eeb2aaa39a50115b51ee48`; `main.pdf` SHA-256 `5bf91f8030042f946f08806d866996574cc6f55e53e9b1d0bebb66fcbea974fb`).
- Builds the three-colored $N=5$ flag algebra (`|F_5^(3)| = 1,251`, `49` types) locally into `verifier/.cache/` on first run and re-verifies all `1,400` general leaves (`838` elementary + `562/562` SDP matched), `781` elementary $q+j$ sub-slice closures, and `905/905` exact rational SDP contractions (`worst max_lhs_Q = -2.168990e-10 < 0`, `min D_diag = 6.765201e-10 > 0`).

### Lean 4.36.0 Verification (`Std`-only)

```bash
lean Erdos128Witness.lean
```

Verified on `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` with `0` errors, `0 sorry`, `0 native_decide`, and standard axioms only. Verified theorems (15): `pentagon_witness`, `a3_face_witness`, `crossing_coefficient`, `two_pentagon_mixture`, `universal_comparison`, `universal_margins`, `universal_489_comparison`, `universal_489_margins`, `universal_489_thresholds`, `universal_61_2500_comparison`, `universal_61_2500_margins`, `universal_61_2500_thresholds`, `universal_487_20000_comparison`, `universal_487_20000_margins`, `universal_487_20000_thresholds`.
