# A Universal Sparse-Half Bound for Triangle-Free Graphs and Two Sharp Families

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C35` (primary), `05C30` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Python Elementary Verifier:** [`verifier/hard_certificate_v2.py`](verifier/hard_certificate_v2.py) (`verifier/certificate.py`, `verifier/audit.py`)
- **Lean 4.33.1 Module:** [`Erdos128Witness.lean`](Erdos128Witness.lean) (6 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Universal sparse-half bound (Theorem 1):** For every finite simple triangle-free graph $G$ of order $n$, some subset of $\lfloor n/2 \rfloor$ vertices spans at most $\frac{489}{20000} n^2$ edges; equivalently,
   $$\beta(G) \le \frac{489}{20000} = 0.024450.$$
   - **Zero-float hybrid universal proof (Section 6.2):** At $T = 489/20000$ with conservative max-degree cap $D = 3678/10000$ ($P(D) \approx 0.02441526 < 489/20000$, $2M = 3197/10000 > 8T$), the dense branch ($m \ge 3197/20000$, $q+j \le 1/25$) is closed across `65/65` leaves (`0` survivors), and the general branch ($m \le 3197/20000$, $q+j \le 2/47$, $x \in [1/3, 1/2]$) is partitioned into `4,368` leaves across `64` slices (`4,264` elementary kills + `104/104` surviving leaves closed across $[0, 410/10000] \cup [410/10000, 418/10000] \cup [418/10000, 2/47]$ by `156` elementary offset-moment kills and `156/156` exact rational Cholesky certificates in the three-colored order-five flag algebra). Independent zero-float disk re-verification of `round7_universal_489_exact_certs.pkl.gz` (SHA-256 `f77463a4cf51cea3717ff36fa57583fb89212488b0cbed003a93a496bcc79054`) checks all `1,251` graphs and `49` PSD blocks per certificate in `409.32s` with worst dual residual $< -7.66 \times 10^{-8} < 0$ and minimum Cholesky diagonal $> 2.299 \times 10^{-9} > 0$.
   - **Standalone elementary rational cover (Section 3):** Without semidefinite programming, `verifier/hard_certificate_v2.py` certifies $\beta(G) \le 2449/100000 = 0.024490$ across `65` dense and `52,165` general cases.
   - **Elementary dense-branch bound (Section 3.6):** On the entire dense branch ($m \ge 3197/20000$, $q+j \le 1/25$), the deletion lemma independently proves $\beta(G) \le 76/3125 = 0.024320$ (with `39` budget intervals and `25` strictly positive quadratic minima on $[1/3, 1/2]$, plus $9/400 < 76/3125$ on $x \le 1/3$), matching the seven-way corner-box three-colored order-five SDP certificates (Section 6.3).
2. **Exact $1/50$ families (Theorem 2):** The conjectured sharp constant $\beta \le 1/50$ holds for every nonnegative vertex weighting of the 8-vertex Andrásfai graph $A_3$ (`5,040` chains) and every mixture of two uniform pentagons with arbitrary triangle-free crossing edges (`25,531` relations).
3. **Obstructions to rounding and odd-moment relaxations (Theorems 3–4):** Exact obstructions on $K_{d,d}$ ($d \ge 2$) for fixed hyperplane-rounding schemes and on a maximum cut of $C_5$ for edge-restricted odd Gram moments.

## Prior Record and External Inputs

- P. Erdős, R. Faudree, J. Pach, and J. Spencer (1988): conjectured $\beta(G) \le 1/50 = 0.02$ (Erdős Problem #128).
- A. A. Razborov (2022, *Sb. Math.* 213): published universal sparse-half bound $\beta(G) \le 27/1024 \approx 0.026367$.
- J. Balogh, F. C. Clemen, and B. Lidický (2021, `arXiv:2103.14179`, Theorem 2): maximum-cut / make-bipartite budgets $q+j \le 2/47$ in general and $q+j \le 1/25$ for edge density $m \ge 3197/20000$, used as external inputs.

## Scope (Unconditional vs. Open)

- **Unconditional:** The universal bound $\beta(G) \le 489/20000 = 0.024450$ (hybrid zero-float cover + 156 exact rational Cholesky certificates), the standalone elementary bound $\beta(G) \le 2449/100000 = 0.024490$ (`52,230` cases), the dense-branch bound $\beta(G) \le 76/3125 = 0.024320$ (for $m \ge 3197/20000$, $q+j \le 1/25$), the two exact $1/50$ weighted families, and the rounding/moment obstructions.
- **Open:** The conjectured universal sharp constant $1/50$ for arbitrary triangle-free graphs remains open.

## Independent Verification

### Python 3.12 Elementary Cover (`2449/100000`, `65` dense + `52,165` general cases)

```bash
cd verifier
python3 -I -S hard_certificate_v2.py
python3 -I -S hard_certificate_v2.py --mutate
```

The first command exits `0`; the `--mutate` negative control exits `1` at $(x, j, Z) = (51/125, 179/5000, 241/500)$.

### Lean 4.33.1 Verification (`Std`-only)

```bash
lean Erdos128Witness.lean
```

Verified theorems (6): `pentagon_witness`, `a3_face_witness`, `crossing_coefficient`, `two_pentagon_mixture`, `universal_comparison`, `universal_margins`.
