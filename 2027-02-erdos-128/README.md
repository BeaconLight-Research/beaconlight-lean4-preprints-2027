# A Universal Sparse-Half Bound for Triangle-Free Graphs and Two Sharp Families (v2)

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ · `dru@drewgarman.dev`)
- **Date:** December 2026* (v2: December 4, 2026; v1: December 2, 2026)
- **Repository:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-02-erdos-128/`, commit `83fc8af8d93df772aee0929e43ec7c97ebaadecf`)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C35` (primary), `05C30` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Python Verifiers (Python $\ge 3.10$):**
  - [`verifier/verify_241_10000_boundary_and_manifest.py`](verifier/verify_241_10000_boundary_and_manifest.py) (standalone pure-stdlib `python3 -O -I -S` reproduction of the Round 11 parameter thresholds, combinatorial foundations, `159/160`-leaf dense-branch cover, all `33` purely elementary general-branch slices, and `70`-entry SHA-256 manifest + receipt check; `--mutate` exits `1`)
  - [`verifier/r11_eriksson_fusion/verify_round11_universal_241_10000.py`](verifier/r11_eriksson_fusion/verify_round11_universal_241_10000.py) (full `python3 -O -I` end-to-end 64/64 zero-gap tree replay + exact rational Cholesky / `int64/120` Eriksson contraction replay across all `2,422` certificates; `SHA256SUMS_64_482.txt` pins all 64 `.json.gz` slices totaling `115.17 MiB` / `120,767,971` bytes)
  - [`verifier/r11_eriksson_fusion/eriksson_exact.py`](verifier/r11_eriksson_fusion/eriksson_exact.py), [`verifier/r11_eriksson_fusion/ATTRIBUTION.md`](verifier/r11_eriksson_fusion/ATTRIBUTION.md), [`verifier/r11_eriksson_fusion/boundary_482.json`](verifier/r11_eriksson_fusion/boundary_482.json), [`verifier/r11_eriksson_fusion/verification_receipt_241_10000.json`](verifier/r11_eriksson_fusion/verification_receipt_241_10000.json)
  - Legacy v1 verifiers retained for backward reproducibility: [`verifier/hard_certificate_v2.py`](verifier/hard_certificate_v2.py), [`verifier/verify_487_20000_and_dense_76.py`](verifier/verify_487_20000_and_dense_76.py), [`verifier/verify_round9_universal_487_20000_from_disk.py`](verifier/verify_round9_universal_487_20000_from_disk.py), `verifier/round9_universal_487_20000_exact_certs.pkl.gz` ($38.2\,\mathrm{MiB}$)
- **Lean 4.36.0 Module:** [`Erdos128Witness.lean`](Erdos128Witness.lean) + pinned [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`, `Std`-only, `18` theorems + `6` definitions, `0` errors, `0` warnings under `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, `100%` `#print axioms` audited)

## Main Theorem Statements

1. **Universal sparse-half bound (Theorem 1, computer-assisted, conditional on BCL Theorem 2):** For every finite simple triangle-free graph $G$ of order $n$, some subset of $\lfloor n/2 \rfloor$ vertices spans at most $\frac{241}{10000} n^2$ edges; equivalently,
   $$\beta(G) \le \frac{241}{10000} = 0.024100.$$
   - **Hybrid Round 11 Eriksson-fusion proof (Section 6.2):** At $T = 241/10000$ with conservative max-degree cap $D = 3701/10000 = 0.370100$ ($P(D) = 4817203/200000000 = 0.024086015 < 241/10000$, exact margin $2797/200000000 = 1.3985 \times 10^{-5}$; $4T(2/3)^2 = 241/5625 > 2/47 = I$, margin $77/264375$; $2M = 3197/10000 > 8T = 241/1250$), the dense branch ($m \ge 3197/20000$, $q+j \le 1/25$) is closed across `159` slice leaves (`160` total including $x \le 1/3$, `0` survivors), and the general branch ($m \le 3197/20000$, $q+j \le 2/47$, $x \in [1/3, 1/2]$) is closed across all `64/64` slices (`3,548` slice leaves / `3,549` total with $x \le 1/3$, `max_tree_depth = 19`, `max_sdp_depth = 12`): `33` purely elementary slices (`0..11`, `43..63`; `2,104` leaves) plus `31` SDP Eriksson-fusion slices (`12..42`; `192` elementary leaves + `1,252` surviving SDP leaves closed across $[0, 410/10000] \cup [410/10000, 418/10000] \cup [418/10000, 2/47]$ by `1,334` re-verified elementary offset-moment kills and `2,422/2,422` exact rational Cholesky certificates, `49` flag types / `1,251` graphs each, scale $D_{\mathrm{sc}} = 10^8$).
   - **Independent End-to-End Verification:** `python3 -O -I r11_eriksson_fusion/verify_round11_universal_241_10000.py --workers 6` (`__debug__=False`, `1,025.16s` on `6` workers, exit `0`; receipt in `verification_receipt_241_10000.json`) replays zero-gap branch-and-bound trees across all `64/64` slices, rebuilds the exact `int64/120` Eriksson basis from scratch, snaps the base three-colored $N=5$ tables to exact rationals ($d \in \{7680, 960000\}$), and verifies all `118,678` flag-type PSD blocks and `2,422 × 1,251` graph evaluations in pure `Fraction`/`int` arithmetic: worst exact dual residual `-5.926427e-09 < -5.92e-09 < 0` (slice `21`), minimum Cholesky diagonal `1803649/2500000000000000 = 2686^2/10^16 = 7.214596e-10 > 0`. Three negative mutation controls (zeroed Cholesky diagonal, perturbed `lam_Q`, dropped SDP leaf) each fail loudly with `ArithmeticError` (exit `1`).
   - **Standalone elementary rational cover (Section 3):** Without semidefinite programming, `verifier/hard_certificate_v2.py` certifies $\beta(G) \le 2449/100000 = 0.024490$ (`65` dense + `52,165` general cases).
   - **Elementary dense-branch bound without degree cap (Section 3.6):** Using only $q+j \le 1/25$, the deletion lemma alone proves $\beta(G) \le 76/3125 = 0.024320$ (`39` budget + `25` deletion kills, smallest minimum `10555869694468174/12551429450595703125 > 0`).
2. **Exact $1/50$ families (Theorem 2):** The conjectured sharp constant $\beta \le 1/50$ holds for every nonnegative vertex weighting of the 8-vertex Andrásfai graph $A_3$ (`5,040` chains) and every mixture of two uniform pentagons with arbitrary triangle-free crossing edges (`25,531` relations).
3. **Obstructions to rounding and odd-moment relaxations (Section 5):** Exact obstructions on $K_{d,d}$ ($d \ge 2$) for fixed hyperplane-rounding schemes (`thm:hyperplane`) and on a maximum cut of $C_5$ for edge-restricted odd Gram moments (`thm:gram`).

## Upstream Credit & External Inputs

- **Lluis Eriksson (`ARR-2026-29E9M584AC9CT82C`, MIT License, [`lluiseriksson/erdos128-matching-intersection`](https://github.com/lluiseriksson/erdos128-matching-intersection)):** Unconditional order-8 bound $\beta(G) \le 31/1250 = 0.024800$ (with zero external cut budgets, following his unconditional $251/10000$ in `ARR-2026-23V2TB4BYA9GZBG2` and $1/40$ in `ARR-2026-2V7YEC5KJJ8M1S46`). Our Round 11 proof explicitly fuses Eriksson's Theorem 3 (Generalized Asymmetric Diamond, `up2_SW2`), Theorem 4 (Bipartite Asymmetric Diamond tightening, `up2_E2`), Corollary 1 (Bipartite Simple Vise, `vise2`), and 2-seed Max-Cut optimality (`mc2`) inequalities in exact `int64/120` arithmetic (`verifier/r11_eriksson_fusion/eriksson_exact.py`).
- **J. Balogh, F. C. Clemen, and B. Lidický (2021, `arXiv:2103.14179`, Theorem 2):** Maximum-cut budgets $q+j \le 2/47$ in general and $q+j \le 1/25$ for $m \ge 3197/20000$ (used as external inputs in Theorem 1; their paper also reports $0.024842$).
- **A. A. Razborov (2022, *Sb. Math.* 213, 109–128):** Published unconditional universal bound $\beta(G) \le 27/1024 \approx 0.026367$ and Sec. 4.5 independent-set completion method.
- **pma1999 (`[Completion]`):** Independent-set completion extension pinned at [`2193a4a06a4ec288a53ae986cdca5c1082abf1bb`](https://github.com/pma1999/erdos-128-sparse-halves/tree/2193a4a06a4ec288a53ae986cdca5c1082abf1bb) (self-contained proof reproduced in Lemma 1 of `main.tex`).

## Verification Commands

### Python $\ge 3.10$ (pure standard library under `-O -I -S`)

```bash
cd verifier
python3 -O -I -S verify_241_10000_boundary_and_manifest.py
python3 -O -I -S verify_241_10000_boundary_and_manifest.py --mutate
python3 -O -I -S hard_certificate_v2.py
python3 -O -I -S hard_certificate_v2.py --mutate
python3 -O -I -S verify_487_20000_and_dense_76.py
```

### Full 64/64 Round 11 Exact Verification (requires the 64 `.json.gz` slice archive pinned in `SHA256SUMS_64_482.txt`)

```bash
cd verifier
python3 -O -I r11_eriksson_fusion/verify_round11_universal_241_10000.py --workers 6
```

### Lean 4.36.0 Verification (`Std`-only, pinned in `lean-toolchain`)

```bash
lean -DwarningAsError=true Erdos128Witness.lean
```

Verified on `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` with `0` errors, `0` warnings, `0 sorry`, `0 native_decide`, and `#print axioms` audited across **100% of all 24 public declarations** (6 definitions + 18 theorems):
- No axioms: `pentagon`, `a3`
- Standard axioms only (`[propext, Classical.choice, Quot.sound]`): `edgeCost`, `pentagonHalf`, `pentagon_witness`, `a3Half`, `a3_face_witness`, `crossing_coefficient`, `two_pentagon_mixture`, `universal_comparison`, `universal_margins`, `universal_489_comparison`, `universal_489_margins`, `completionEnvelopeBelowBend`, `universal_489_thresholds`, `universal_61_2500_comparison`, `universal_61_2500_margins`, `universal_61_2500_thresholds`, `universal_487_20000_comparison`, `universal_487_20000_margins`, `universal_487_20000_thresholds`, `universal_241_10000_comparison`, `universal_241_10000_margins`, `universal_241_10000_thresholds`.

## Version History

- **v1 (December 2, 2026):** Universal bound $\beta(G) \le 487/20000 = 0.024350$ (Round 9, $D = 1473/4000$, `65/65` dense leaves, `562` SDP leaves / `905` exact rational Cholesky certificates), standalone elementary `2449/100000`, dense-branch `76/3125`, exact `1/50` families, and hyperplane/odd-Gram obstructions.
- **v2 (December 4, 2026*):** Upgraded universal bound to $\beta(G) \le 241/10000 = 0.024100$ (Round 11 Eriksson fusion, $D = 3701/10000$, `159/160` dense leaves, `64/64` general-branch slices verified across `2,296` elementary leaves, `1,252` SDP leaves, `1,334` elementary `q+j` sub-slice kills, and `2,422` exact rational Cholesky certificates with worst dual residual `< -5.92e-09`), crediting Lluis Eriksson (`ARR-2026-29E9M584AC9CT82C`, MIT); expanded `Erdos128Witness.lean` to `18` Lean 4.36.0 theorems with `100%` `#print axioms` audit and pinned `lean-toolchain` (`83fc8af8d93df772aee0929e43ec7c97ebaadecf`).
