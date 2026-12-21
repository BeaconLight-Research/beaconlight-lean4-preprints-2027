r"""
Round 3 v2: Full 3-Colored N=5 Flag-Algebra SDP for Erdos #128 (Model A + S_v, T_v, R_v).
Adds three exact degree-5 vertex-conditioned halves (all valid for every v in V since d(v) <= 1/2 <= y):
  - S_v = X U rand_{y1}(Y \ N(v))                        [+ Model A opt: e(S) <= e(S_v)]
  - T_v = (X \ N(v)) U rand_{y1 + d_X(v)}(Y \ N(v))      [exact degree 5]
  - R_v = N(v) U rand_{1/2 - d(v)}(Y \ N(v))             [exact degree 5]
"""
import itertools
import time
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra, blowup_density_vector
from solve_3col_n4 import build_psd_blocks
from solve_3col_n5 import compute_3col_n5_constraints, solve_beta_n5


def compute_STR_rules(graphs):
    t0 = time.time()
    num_H = len(graphs)
    perms5 = list(itertools.permutations(range(5)))
    n_perms = float(len(perms5))

    opt_Sv = np.zeros((3, num_H))
    f_Sv = np.zeros((3, num_H))
    g_Sv = np.zeros((3, num_H))

    f_Tv = np.zeros((3, num_H))
    g_Tv = np.zeros((3, num_H))

    f_Rv = np.zeros((3, num_H))
    g_Rv = np.zeros((3, num_H))

    for h_idx, (HA, Hc) in enumerate(graphs):
        for p0, p1, p2, p3, p4 in perms5:
            vc = Hc[p0]
            # Denominator factor for all three: (y - d_Y(v))^2 on (p1, p2)
            yn1 = 1 if (Hc[p1] in (1, 2) and not HA[p0][p1]) else 0
            yn2 = 1 if (Hc[p2] in (1, 2) and not HA[p0][p2]) else 0

            if yn1 and yn2:
                g_Sv[vc, h_idx] += 1.0 / n_perms
                g_Tv[vc, h_idx] += 1.0 / n_perms
                g_Rv[vc, h_idx] += 1.0 / n_perms

            if not HA[p3][p4]:
                continue

            c3, c4 = Hc[p3], Hc[p4]
            e03, e04 = HA[p0][p3], HA[p0][p4]
            yn3 = 1 if (c3 in (1, 2) and not e03) else 0
            yn4 = 1 if (c4 in (1, 2) and not e04) else 0
            xn3 = 1 if (c3 == 0 and not e03) else 0
            xn4 = 1 if (c4 == 0 and not e04) else 0

            # S_v weights
            y1_1 = 1 if Hc[p1] == 1 else 0
            y1_2 = 1 if Hc[p2] == 1 else 0
            is_q = 1 if (c3 == 0 and c4 == 0) else 0
            is_e01_11 = 1 if (c3 in (0, 1) and c4 in (0, 1) and not is_q) else 0
            is_x_yn = 1 if ((c3 == 0 and yn4) or (c4 == 0 and yn3)) else 0
            is_yn_yn = 1 if (yn3 and yn4) else 0

            f_Sv[vc, h_idx] += 0.5 * (yn1 * yn2 * is_q + yn1 * y1_2 * is_x_yn + y1_1 * y1_2 * is_yn_yn) / n_perms
            opt_Sv[vc, h_idx] += 0.5 * (yn1 * y1_2 * is_x_yn + y1_1 * y1_2 * is_yn_yn - yn1 * yn2 * is_e01_11) / n_perms

            # T_v weights: num_T = y1 + d_X(v) = I(c==1) + I(c==0 and A[v,w]==1)
            t1 = (1 if Hc[p1] == 1 else 0) + (1 if (Hc[p1] == 0 and HA[p0][p1]) else 0)
            t2 = (1 if Hc[p2] == 1 else 0) + (1 if (Hc[p2] == 0 and HA[p0][p2]) else 0)
            is_xn_xn = 1 if (xn3 and xn4) else 0
            is_xn_yn = 1 if ((xn3 and yn4) or (xn4 and yn3)) else 0
            f_Tv[vc, h_idx] += 0.5 * (yn1 * yn2 * is_xn_xn + yn1 * t2 * is_xn_yn + t1 * t2 * is_yn_yn) / n_perms

            # R_v weights: num_R = 1/2 - d(v) = 0.5 - A[v, w]
            r1 = 0.5 - HA[p0][p1]
            r2 = 0.5 - HA[p0][p2]
            is_nv_yn = 1 if ((e03 and yn4) or (e04 and yn3)) else 0
            f_Rv[vc, h_idx] += 0.5 * (yn1 * r2 * is_nv_yn + r1 * r2 * is_yn_yn) / n_perms

    print(f"Computed S_v, T_v, R_v exact degree-5 rules in {time.time()-t0:.2f}s", flush=True)
    return opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv


def main():
    data = build_3col_flag_algebra(5)
    cons = compute_3col_n5_constraints(data["graphs"])
    opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv = compute_STR_rules(data["graphs"])

    # Verify ALL new rules on C5!
    adj_c5 = [
        [0, 1, 0, 0, 0, 1],
        [1, 0, 1, 0, 0, 0],
        [0, 1, 0, 1, 1, 0],
        [0, 0, 1, 0, 0, 1],
        [0, 0, 1, 0, 0, 1],
        [1, 0, 0, 1, 1, 0],
    ]
    col_c5 = [0, 2, 0, 1, 2, 2]
    wt_c5 = [0.2, 0.2, 0.2, 0.1, 0.1, 0.2]
    p_c5 = blowup_density_vector(5, data["graphs"], adj_c5, col_c5, wt_c5)
    for name, mat in [("opt_Sv", opt_Sv), ("Sv@0.02", f_Sv - 0.02 * g_Sv),
                      ("Tv@0.02", f_Tv - 0.02 * g_Tv), ("Rv@0.02", f_Rv - 0.02 * g_Rv)]:
        mv = float(np.min(mat @ p_c5))
        print(f"  C5 check min({name}) = {mv:.3e}")
        if not (mv > -1e-12): raise AssertionError('Assertion failed')
    print("  ALL S_v, T_v, R_v C5 CHECKS PASSED!", flush=True)

    cons_v2 = dict(cons)
    cons_v2["SwapA_mat"] = np.vstack([cons["SwapA_mat"], opt_Sv])
    sh = list(cons["sh_rules"])
    for c in (0, 1, 2):
        sh.append((f"Sv_c{c}", f_Sv[c], g_Sv[c]))
        sh.append((f"Tv_c{c}", f_Tv[c], g_Tv[c]))
        sh.append((f"Rv_c{c}", f_Rv[c], g_Rv[c]))
    cons_v2["sh_rules"] = sh

    blocks = build_psd_blocks(data)
    num_H = len(data["graphs"])

    solve_beta_n5("1. 3-Col N=5 v2 (+STR) | ZERO EXTERNAL INPUTS", num_H, blocks, cons_v2, lo=0.025, hi=0.028, steps=10)
    solve_beta_n5("2. 3-Col N=5 v2 (+STR) | BCL GENERAL (q+j<=2/47, m<=0.15985)", num_H, blocks, cons_v2,
                  bcl_budget=2.0/47.0, m_max=3197.0/20000.0, lo=0.023, hi=0.0265, steps=10)
    solve_beta_n5("3. 3-Col N=5 v2 (+STR) | BCL DENSE   (q+j<=1/25, m>=0.15985)", num_H, blocks, cons_v2,
                  bcl_budget=1.0/25.0, m_min=3197.0/20000.0, lo=0.023, hi=0.0260, steps=10)


if __name__ == "__main__":
    main()
