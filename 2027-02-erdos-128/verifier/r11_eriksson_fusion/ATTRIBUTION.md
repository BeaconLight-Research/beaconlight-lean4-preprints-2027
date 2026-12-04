# Attribution — Erdős Problem #128 Round 11 Eriksson-Fusion Certification

This directory (`r11_eriksson_fusion/`) fuses exact zero-float rational inequalities derived from the work of **Lluis Eriksson** into our 3-colored $N=5$ flag-algebra continuous branch-and-bound + exact rational Cholesky certification framework at $T = 482/20000 = 241/10000 = 0.024100$ ($D = 3701/10000$).

## Upstream Credit

- **Author:** Lluis Eriksson
- **Record / Identifier:** `ARR-2026-29E9M584AC9CT82C`
- **Repository:** <https://github.com/lluiseriksson/erdos128-matching-intersection>
- **License:** MIT License

## Fused Mathematical Components

The following exact structural inequalities from Eriksson (`ARR-2026-29E9M584AC9CT82C`) are lifted into exact integer-numerator (`int64 / 120`, $120 = 5!$) degree-5 3-colored flag-algebra bases in `eriksson_exact.py` and verified with zero floating-point arithmetic (`fractions.Fraction` + arbitrary-precision integer Cholesky factors `L_int @ L_int.T`):

1. **Theorem 3 (Generalized Asymmetric Diamond)** — applied to 2-seed general sets $B_2 = N_X(v) \cup (Y \setminus N_Y(u))$ (`up2_SW2`, 6 color/cut modes) over exact rational parameter grids $(\delta, \kappa) \in \text{DK\_GRID\_Q}$ and $\lambda \in \text{LAMS\_Q}$.
2. **Theorem 4 (Bipartite Asymmetric Diamond Tightening)** — applied to 2-seed bipartite union neighborhoods $U = N(u) \cup N(v)$ for non-adjacent seeds $u \not\sim v$ (`up2_E2`, 6 color pairs) with exact box-tightened $M_{\max} = 2 m_{\mathrm{hi}} - 8 c$ and exact rational multiplier $\theta = M_{\max} / (M_{\max} + 2 w_0 c \lambda)$.
3. **Corollary 1 (Bipartite Simple Vise)** — 2-seed bipartite simple vise inequalities ($\rho - r_U - 8c \ge 0$) lifted across all 1-vertex extensions (`vise2`).
4. **2-Seed Max-Cut Optimality Inequalities** — exact degree-5 lifted 2-seed Max-Cut optimality constraints ($r_U + r_D - 2(q+j) \ge 0$) across all 1-vertex extensions (`mc2`).

## Integration Summary

- **Continuous Branch-and-Bound + Boundary Certification:** 3-colored $N=5$ flag-algebra SDP (`|F_5^(3)| = 1251`, 49 types) with exact rational `fractions.Fraction` interval arithmetic (`start_depth = 4`, `max_depth = 14`), elementary $x \le 1/3$ kill, and dense-branch ($m \ge M$, 159 slice leaves / 160 total) exact cover.
- **Zero-Float Exact Rational Verification:** Every SDP leaf certificate is rounded to `round_D = 10^8` exact rational dual weights and exact lower-triangular integer Cholesky factors $L \in \mathbb{Z}^{k \times k}$ ($L_{ii} > 0$), then verified with `max_lhs_Q < 0` in pure exact arithmetic (`verify_r11_cert_exact`) before persisting to `certs_482/slice_XX.json.gz` with per-file `SHA-256` digests in `progress_482.json`.
