# Exact Contact Parameters and Machine-Verified Certificates for Spherical Codes

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.MG` (primary), `math.CO` (cross-list)
- **MSC2020:** `52C17` (primary), `05B30`, `68V20` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4 Modules (`4` modules, `83` public theorems, `25` public lemmas, `108` public declarations; `0 sorry`, `0 native_decide`, standard axioms only):**
  - [`TammesRound11Records.lean`](TammesRound11Records.lean) (31 public theorems, 3 public lemmas; 34 public declarations; verified on Lean 4.35.0 and Lean 4.33.1)
  - [`TammesRound10Records.lean`](TammesRound10Records.lean) (27 public theorems, 22 public lemmas; 49 public declarations; verified on Lean 4.35.0 and Lean 4.33.1)
  - [`TammesExactCerts.lean`](TammesExactCerts.lean) (13 theorems; verified on Lean 4.33.1)
  - [`TammesOrthoplexFamily.lean`](TammesOrthoplexFamily.lean) (12 public theorems; verified on Lean 4.33.1)

## Main Theorem Statements

1. **Delsarte LP sharpness (Theorem 1):** The 5-demicube on $S^4$ ($d=5$) and Schläfli polytope $2_{21}$ on $S^5$ ($d=6$) attain $A(5, 1/5) = 16$ and $A(6, 1/4) = 27$, respectively, with kernel-checked Delsarte polynomial expansions and sign certificates (`TammesExactCerts.lean`), alongside four rank-four Gram witnesses on $S^3$ ($d=4$), including a compact block-Schur form of the Ballinger et al. 12-point Gram matrix.
2. **Degree-6 real-root isolation on $S^3$ (Theorem 2):** Two $\mathbb{Z}/13\mathbb{Z}$-orbits form a 26-point unit tight frame on $S^3$ ($d=4$) with 78 contacts whose contact parameter is the unique root in $(540789/10^6, 540790/10^6)$ of $p(t) = 3392t^6 + 2112t^5 - 496t^4 - 656t^3 - 132t^2 + 6t - 1$.
3. **Rotated orthoplex antiprism family (Theorem 3):** For any $m \ge 2$ and any $m \times m$ weighing matrix $M$ with entries $M_{ij} \in \{0, \pm 1\}$ and $MM^T = s I_m$ ($s > 0$), the rotated orthoplex antiprism of $N = 4m$ points on $S^m$ (ambient dimension $d = m + 1$) has exact contact parameter $t^*(m,s) = 1/(2\sqrt{s}+1)$, $(2m - 2 + s)$-regularity, explicit Gram spectrum, and geometric tight-frame collapse exclusively for the cube $(m, s) = (2, 1)$ and the 5-demicube $(4, 4)$.
4. **Universal $m$-simplex generalized-weighing antiprism family, orthogonal direct-sum lifts $X \oplus O_r$, and 30 pre-Borisov benchmark improvements (16 standing / 14 superseded by Borisov 2026; Theorems 4 and 5):** For $m \ge 1$ and any $km \times km$ real block-weighing matrix $W \in (\{0\} \cup \rho(G))^{k \times k}$ of weight $s \ge 1$ over a simplex-permuting subgroup $G \le S_{m+1}$, the $N = 2(m+1)k$ antiprism on $S^{mk}$ ($d = mk + 1$) has exact contact parameter $t^*(m, s) = (2m\sqrt{s} - 1)/(4m^2 s - 1) = 1/(2m\sqrt{s} + 1)$ solving $(4m^2 s - 1)t^2 + 2t - 1 = 0$, with a rational-Gram subsequence $t^* = 1/(2mr + 1) \in \mathbb{Q}$ when $s = r^2$. For any spherical code $X \subset S^{d-1}$ with bound $t \ge 0$, the orthogonal direct sum $X \oplus O_r \subset S^{d+r-1}$ preserves $t$. Four explicit weighing matrices and their $X \oplus O_r$ lifts yield **30 strict improvements** over the **December 1, 2026 pre-Borisov snapshot** of Henry Cohn's Table of Spherical Codes across $d \in [25, 32]$; against live `spherical-codes.org` on **December 4, 2026**, **16 remain standing world records** (credited to Drew Garman) and **14 were subsequently superseded by Vadim Borisov (2026)**:
   - **$S^{24}$ ($d = 25$), $N \in \{69..72\}$ and $S^{25}$ ($d = 26$), $N \in \{72..74\}$ [7 STANDING]:** via 2-block circulant $BH(12, 3)$ and $\oplus O_1$: $191 t^2 + 2t - 1 = 0$, $t^* = (8\sqrt{3} - 1)/191 \approx 0.067311028589$ (credited live at $(25, 72)$ and $(26, 74)$ with rounded-up upper bound `0.067311028590`). The $\oplus O_2$ lift at $(27, 75..76)$ [2 superseded by Borisov 2026 at `0.067310143292`].
   - **$S^{28}$ ($d = 29$), $N \in \{80..84\}$ and $S^{29}$ ($d = 30$), $N \in \{83..86\}$ [9 STANDING]:** via Paley-3 $CW(14, 13)$ and $\oplus O_1$: $207 t^2 + 2t - 1 = 0$, $t^* = (4\sqrt{13} - 1)/207 \approx 0.064841570540$ (credited live at $(29, 84)$ and $(30, 86)$ with rounded-up upper bound `0.064841570541`). The $\oplus O_2, O_3$ lifts at $(31, 87..88)$ and $(32, 90)$ [3 superseded by Borisov 2026 at `0.064837350823` and `0.064747676842`].
   - **Rational-Gram witness on $S^{30}$ ($d = 31$), $N \in \{78..80\}$ and $S^{31}$ ($d = 32$), $N \in \{80..82\}$ [6 superseded by Borisov 2026 at `0.050065921897`]:** via Paley $GW(10, 9; \mathbb{Z}_4)$ over $\mathbb{F}_9$ ($m = 3, s = 9$) and $\oplus O_1$: $19t - 1 = 0$, $t^* = 1/19 \approx 0.052631578947$, 63-regular on $S^{30}$ (beat Dec 1, 2026 baseline `0.058188` at $(31, 80)$ by `-0.005557`).
   - **$S^{30}$ ($d = 31$), $N \in \{89, 90\}$ and $S^{31}$ ($d = 32$), $N = 92$ [3 superseded by Borisov 2026 at `0.066432777020`]:** via Kronecker $CW(15, 12) = F_3 \otimes CW(5, 4)$ ($m = 2, s = 12$) and $\oplus O_1$: $191t^2 + 2t - 1 = 0$, $t^* = (8\sqrt{3} - 1)/191 \approx 0.067311028589$, 66-regular on $S^{30}$ (beat Dec 1, 2026 baseline `0.069720` at $(31, 90)$ by `-0.002409`).
5. **Cubic codes on $S^4$ and opposite-simplex bipyramid (Section 5, Theorem 6):** Three-latitude $(5 + 5 + 10)$ realization on $S^4$ ($d = 5, N = 20$) solving $5t^3 + 13t^2 - t - 1 = 0$, plus self-contained verification of the opposite-simplex bipyramid cubic $d(d-2)^2 t^3 - d^2 t^2 - dt + 1 = 0$ of Ballinger et al. for $2d + 1$ points on $S^{d-1}$ ($d \ge 4$).

## Prior Record

- P. Delsarte, J. M. Goethals, and J. J. Seidel (1977), *Spherical codes and designs*; A. T. Butson (1962), *Generalized Hadamard matrices*; W. de Launey and D. Flannery (2011), *Algebraic Design Theory*; T. Ericson and V. Zinoviev (2001), *Codes on Euclidean Spheres*; B. Ballinger et al. (2009), *Experimental study of energy-minimizing point configurations on spheres*; D. de Laat, N. M. Leijenhorst, and W. H. H. de Muinck Keizer (2024), *Optimality and uniqueness of the $D_4$ root system*; N. M. Leijenhorst (2025), Delft Ph.D. thesis; H. Cohn, *Table of spherical codes* (`https://hdl.handle.net/1721.1/153543`).

## Scope (Lean 4 Kernel vs. Geometric Proofs)

- **Lean 4 kernel (`0 sorry`, `0 native_decide`, standard axioms only):** `TammesRound11Records.lean` verifies the scalar $m$-simplex identities, orthogonal direct-sum lift feasibility ($X \oplus O_r$), vector-level feasibility ($\le t^*$) of the $m = 3$ regular-tetrahedron antiprism and $80$-point code at threshold $1/19$ on $S^{30}$, kernel-decided orthogonality of Paley $GW(10, 9; \mathbb{Z}_4)$ and $CW(15, 12) = F_3 \otimes CW(5, 4)$, and all 21 additional December 1, 2026 pre-Borisov benchmark inequalities across $S^{25}$–$S^{31}$ (7 standing, 14 superseded by Borisov 2026). `TammesRound10Records.lean` verifies vector-level feasibility ($\le t^*$) of the complex $k$-triangle antiprism on $\mathbb{C}^k \times \mathbb{R}$, kernel-decided $\mathbb{Z}[\omega]$ orthogonality of $BH(12, 3)$, $CW(14, 13)$, $CW(5, 4)$, and $BH(9, 3)$, rational-threshold feasibility at $1/9$ on $S^{10}$ and $1/13$ on $S^{18}$, all 9 standing base strict benchmark inequalities on $S^{24}$ and $S^{28}$, and $S^4$ cubic root isolation and margin. `TammesExactCerts.lean` verifies Delsarte LP sharpness arithmetic for $d = 5, 6$ and sextic root isolation on $S^3$. `TammesOrthoplexFamily.lean` verifies the arithmetic equation $m^2 = 4s$ for $s \in \{m - 1, m\}$, exact roots $1/5$ and $1/7$, root isolations for $S^6$ and $S^8$, and contact-formula evaluations at six parameter pairs.
- **Geometric & algebraic proofs in `main.tex`:** Entrywise Gram rationality, exact contact attainment ($s(X) = t^*$, including surviving-base-neighbor attainment for all Table 1 deletions), contact regularity, Gram spectra, PSD/rank via the frame operator, tight-frame collapse geometry, harmonic positivity, and symbolic resultant elimination. See [`BUILD_RECEIPT.md`](BUILD_RECEIPT.md) for current SHA-256 hashes and the complete 108-declaration inventory.

## Lean 4 Verification

From any Lean 4.33.1 (or Lean 4.35.0 for `TammesRound10Records.lean` and `TammesRound11Records.lean`) workspace with `Mathlib`:

```bash
lake env lean TammesExactCerts.lean
lake env lean TammesOrthoplexFamily.lean
lake env lean TammesRound10Records.lean
lake env lean TammesRound11Records.lean
```
