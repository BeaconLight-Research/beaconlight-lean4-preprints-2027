# Exact Contact Parameters and Machine-Verified Certificates for Spherical Codes

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.MG` (primary), `math.CO` (cross-list)
- **MSC2020:** `52C17` (primary), `05B30`, `68V20` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4 Modules:**
  - [`TammesRound10Records.lean`](TammesRound10Records.lean) (27 public theorems, 22 public lemmas; 49 public declarations; verified on Lean 4.33.1 and Lean 4.35.0; `0 sorry`, `0 native_decide`, standard axioms only)
  - [`TammesExactCerts.lean`](TammesExactCerts.lean) (13 theorems; `0 sorry`, `0 native_decide`, standard axioms only)
  - [`TammesOrthoplexFamily.lean`](TammesOrthoplexFamily.lean) (12 public theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Delsarte LP sharpness (Theorem 1):** The 5-demicube on $S^4$ ($d=5$) and Schläfli polytope $2_{21}$ on $S^5$ ($d=6$) attain $A(5, 1/5) = 16$ and $A(6, 1/4) = 27$, respectively, with kernel-checked Delsarte polynomial expansions and sign certificates (`TammesExactCerts.lean`), alongside four rank-four Gram witnesses on $S^3$ ($d=4$), including a compact block-Schur form of the Ballinger et al. 12-point Gram matrix.
2. **Degree-6 real-root isolation on $S^3$ (Theorem 2):** Two $\mathbb{Z}/13\mathbb{Z}$-orbits form a 26-point unit tight frame on $S^3$ ($d=4$) with 78 contacts whose contact parameter is the unique root in $(540789/10^6, 540790/10^6)$ of $p(t) = 3392t^6 + 2112t^5 - 496t^4 - 656t^3 - 132t^2 + 6t - 1$.
3. **Rotated orthoplex antiprism family (Theorem 3):** For any $m \ge 2$ and any $m \times m$ weighing matrix $M$ with entries $M_{ij} \in \{0, \pm 1\}$ and $MM^T = s I_m$ ($s > 0$), the rotated orthoplex antiprism of $N = 4m$ points on $S^m$ (ambient dimension $d = m + 1$) has exact contact parameter $t^*(m,s) = 1/(2\sqrt{s}+1)$, $(2m - 2 + s)$-regularity, explicit Gram spectrum, and geometric tight-frame collapse exclusively for the cube $(m, s) = (2, 1)$ and the 5-demicube $(4, 4)$.
4. **Complex Butson-3 / Paley-3 $k$-triangle antiprism family and 9 new records (Theorem 4):** For $k \ge 2$ and any $k \times k$ complex weighing matrix $W \in \{0, 1, \omega, \omega^2\}^{k \times k}$ with $WW^* = s I_k$ ($s \ge 1$), the $N = 6k$ antiprism on $S^{2k}$ ($d = 2k + 1$) has exact contact parameter $t^*(s) = (4\sqrt{s} - 1)/(16s - 1)$ solving $(16s - 1)t^2 + 2t - 1 = 0$, $(3k - 3 + 2s)$-regularity, and unique tight-frame collapse at $(k, s) = (2, 1)$. Two explicit Eisenstein-integer witnesses yield **9 strict improvements** over Henry Cohn's Table of Spherical Codes:
   - **$S^{24}$ ($d = 25$), $N \in \{69, 70, 71, 72\}$** via 2-block circulant $BH(12, 3)$: $191 t^2 + 2t - 1 = 0$, $t^* = (8\sqrt{3} - 1)/191 \approx 0.067311028589$ (beats `0.073124` at $N=72$ by `-0.005813`).
   - **$S^{28}$ ($d = 29$), $N \in \{80, 81, 82, 83, 84\}$** via Paley-3 $CW(14, 13)$: $207 t^2 + 2t - 1 = 0$, $t^* = (4\sqrt{13} - 1)/207 \approx 0.064841570540$ (beats `0.072018` at $N=84$ by `-0.007176`).
5. **Cubic codes on $S^4$ and opposite-simplex bipyramid (Section 5, Theorem 5):** Three-latitude $(5 + 5 + 10)$ realization on $S^4$ ($d = 5, N = 20$) solving $5t^3 + 13t^2 - t - 1 = 0$, plus self-contained verification of the opposite-simplex bipyramid cubic $d(d-2)^2 t^3 - d^2 t^2 - dt + 1 = 0$ of Ballinger et al. for $2d + 1$ points on $S^{d-1}$ ($d \ge 4$).

## Prior Record

- P. Delsarte, J. M. Goethals, and J. J. Seidel (1977), *Spherical codes and designs*; A. T. Butson (1962), *Generalized Hadamard matrices*; T. Ericson and V. Zinoviev (2001), *Codes on Euclidean Spheres*; B. Ballinger et al. (2009), *Experimental study of energy-minimizing point configurations on spheres*; D. de Laat, N. M. Leijenhorst, and W. H. de Muinck Keizer (2024), *Optimality and uniqueness of the $D_4$ root system*; N. M. Leijenhorst (2025), Delft Ph.D. thesis; H. Cohn, *Table of spherical codes* (`hdl.handle.net/1721.1/153543`).

## Scope (Unconditional vs. Conditional)

- **Unconditional (Lean 4 kernel + exact proof):** `TammesRound10Records.lean` formalizes the full vector-level complex $k$-triangle antiprism construction on $\mathbb{C}^k \times \mathbb{R}$, kernel-decided $\mathbb{Z}[\omega]$ orthogonality for $BH(12, 3)$, $CW(14, 13)$, $CW(5, 4)$, and $BH(9, 3)$, existence and benchmark-beating inequalities for all 9 new records on $S^{24}$ and $S^{28}$, rational-Gram codes on $S^{10}$ and $S^{18}$, and the $S^4$ cubic root isolation and margin. `TammesExactCerts.lean` verifies Delsarte LP sharpness arithmetic for $d = 5, 6$ and sextic root isolation on $S^3$. `TammesOrthoplexFamily.lean` verifies the arithmetic equation $m^2 = 4s$ for $s \in \{m - 1, m\}$, exact roots $1/5$ and $1/7$, root isolations for $S^6$ and $S^8$, and contact-formula evaluations at six parameter pairs $(m, s) \in \{(4,4),(6,5),(8,8),(10,9),(12,12),(14,13)\}$, while the geometric equivalence and general weighing-matrix classification are proved in `main.tex`.

## Lean 4 Verification

From any Lean 4.33.1 (or Lean 4.35.0 for `TammesRound10Records.lean`) workspace with `Mathlib`:

```bash
lake env lean TammesExactCerts.lean
lake env lean TammesOrthoplexFamily.lean
lake env lean TammesRound10Records.lean
```
