# A Kernel-Verified Rational Reflection Trap in Shifted Gaussian Weil Sums (`489/1585`)

Lean 4.36.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`, zero Mathlib imports) and standalone Python exact-rational verifier for the rational reflection-separation phenomenon comparing completed-zero shifted Gaussian Weil sums for $\zeta(s)$ and the standard mod-5 Davenport–Heilbronn function $f_{\mathrm{DH}}(s)$ centered at $T = 85.699348$ (the ordinate of the first off-line zero $\rho_0 \approx 0.808517 + 85.699348\,i$ of $f_{\mathrm{DH}}(s)$).

## Files

- `WeilDhReflection.lean` — 228-line Lean 4.36.0 proof of five theorems (`signs`, `denominator`, `global_signs`, `zeta_global_pos`, `least_denominator`) proving global positivity of $W_\zeta$ and exact Farey minimality ($q \ge 1585$, unique minimizer $489/1585$) for every real moment triple inside the pinned $10^{-24}$ enclosure box.
- `weil_dh_reflection.py` — Standalone stdlib-only exact-rational verifier (`--self-test`) checking all 6 box endpoints, both contour parameterizations `(9/4, 1/60)` and `(19/8, 1/72)`, the reflection-difference identity $D(p,q,e) - D(-p,q,e) = 2(2d_b + 1)pq$, the $d_b = 0$ symmetry control, Farey minimality $q \ge 1585$, sign separation at $\pm 489/1585$, and strict-inclusion counterexamples $663/2149$ and $1869/6058$ inside $(29/94, 460/1491)$.
- `weil_dh_nodal_compare.json` — Pinned $10^{-24}$-wide outward-rounded `mpmath.iv` contour moment enclosures.
- `main.tex` / `main.pdf` — Preprint manuscript.

## Quick Verification

```bash
lean WeilDhReflection.lean
python3 weil_dh_reflection.py --self-test
```

## SHA-256 Digests

- `WeilDhReflection.lean`: `1128e2df386da8c1381f06bcd97c0123e581f64dbec7fdb58bc057695765826b`
- `weil_dh_reflection.py`: `b8afa373c0f4e1709ef7314011469a2e2c4971ff7da92eb40808ddb549c5ad08`
- `weil_dh_nodal_compare.json`: `6d645d033472a45ddf2b2173eca2293d3cc46c4caefdda82906a3a442409192e`

*Scope:* Single-family separation phenomenon between $\zeta(s)$ and $f_{\mathrm{DH}}(s)$; makes no inference regarding the Riemann Hypothesis.
