# Exact Contact Parameters and Machine-Verified Certificates for Spherical Codes

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.MG` (primary), `math.CO` (cross-list)
- **MSC2020:** `52C17` (primary), `05B30`, `68V20` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Modules:**
  - [`TammesExactCerts.lean`](TammesExactCerts.lean) (13 theorems; `0 sorry`, `0 native_decide`, standard axioms only)
  - [`TammesOrthoplexFamily.lean`](TammesOrthoplexFamily.lean) (12 theorems; `0 sorry`, `0 native_decide`, standard axioms only)

## Main Theorem Statements

1. **Delsarte LP sharpness (Theorem 1):** The 5-demicube and Schläfli polytope $2_{21}$ attain $A(5, 1/5) = 16$ and $A(6, 1/4) = 27$, respectively, with kernel-checked Delsarte polynomial expansions and sign certificates.
2. **Degree-6 real-root isolation on $S^3$ (Theorem 2):** Two $\mathbb{Z}/13\mathbb{Z}$-orbits form a 26-point unit tight frame on $S^3$ with 78 contacts whose contact parameter is the unique root in $(540789/10^6, 540790/10^6)$ of $p(t) = 3392t^6 + 2112t^5 - 496t^4 - 656t^3 - 132t^2 + 6t - 1$.
3. **Rotated orthoplex antiprism family (Theorem 3):** For any $m \times m$ weighing matrix $M$ ($MM^T = s I_m$, $s > 0$), the rotated orthoplex antiprism on $S^m$ has explicit contact parameter, regularity, and Gram spectrum, and tight-frame collapse occurs exclusively for the cube $(m, s) = (2, 1)$ and the 5-demicube $(4, 4)$.
4. **Opposite-simplex bipyramid (Theorem 4):** Exact cubic contact-parameter polynomial $d(d-2)^2 t^3 - d^2 t^2 - dt + 1 = 0$ and $(3d^2 - d)/2$ contacts for $d \ge 4$.

## Prior Record

- P. Delsarte, J. M. Goethals, and J. J. Seidel (1977), *Spherical codes and designs*; T. Ericson and V. Zinoviev (2001), *Codes on Euclidean Spheres*; B. Ballinger et al. (2009), *Experimental study of energy-minimizing point configurations on spheres*.

## Scope (Unconditional vs. Conditional)

- **Unconditional:** All Delsarte LP sharpness arithmetic, real-root isolations, rotated orthoplex antiprism family theorems, and tight-frame collapse classifications are proved unconditionally.

## Lean 4.33.1 Verification

From any Lean 4.33.1 workspace with `Mathlib`:

```bash
lake env lean TammesExactCerts.lean
lake env lean TammesOrthoplexFamily.lean
```
