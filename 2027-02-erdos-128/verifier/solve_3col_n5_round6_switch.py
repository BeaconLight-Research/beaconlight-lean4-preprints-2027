r"""
Round 6 Breakthrough Test: Exact Degree-4/5 Edge-Rooted Switched-Cut Rules (SW1 & SW2)!
For any pair (u in X, v in Y) (conditioned on uv in E, or uv not in E):
  - SW1: B1(u,v) = N_X(v) U N_Y(u),        A1 = V \ B1
  - SW2: B2(u,v) = N_X(v) U (Y \ N_Y(u)),  A2 = V \ B2
Both (A_k, B_k) are valid bipartitions of V(G) for EVERY (u, v)!
Thus:
  1. Max-Cut Optimality (degree 4):
       uncut(A_k, B_k) - (q + j) >= 0.
  2. Switched-Cut Imbalance Floor (exact degree 4, valid for every m <= M and every lambda > 0):
       (uncut(A_k, B_k) + M*lam + (M/lam)*h^2) - c * (2 + 4*lam + (8 + 4/lam)*h^2) >= 0
     where h = |B_k(u,v)| - 1/2.
We test these on the worst general-branch slices x=[0.405,0.406], [0.385,0.386], [0.408,0.409]!
"""
import itertools
import time
from fractions import Fraction as Q
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra, blowup_density_vector
from solve_3col_n5_round4 import make_solver_context, imbalance_floor_rules
from solve_3col_n5_round4_grid import compute_Uv_rules
from solve_3col_n5_round5_7box import excluded_y
from solve_3col_n5_round6_densify import build_densify_basis


def compute_switched_cut_rules(graphs, M_val=3197.0/20000.0, lambdas=(0.015, 0.03, 0.06, 0.12)):
    """
    Compute exact degree-4 (evaluated on 4-tuples inside 5-vertex flags, averaged over 5! perms)
    switched-cut vectors for SW1 and SW2, conditioned on:
      mode 0: u in X, v in Y, A[u,v] == 1 (crossing edge)
      mode 1: u in X, v in Y, A[u,v] == 0 (crossing non-edge)
      mode 2: u in X, v in Y_1, A[u,v] == 1
      mode 3: u in X, v in Y_2, A[u,v] == 1
    Returns:
      mc_rows: array of (uncut(A_k, B_k) - (q+j)) >= 0
      f_rows, g_rows: arrays for (f - c*g) >= 0 at each lambda in lambdas
    """
    t0 = time.time()
    num_H = len(graphs)
    perms4 = list(itertools.permutations(range(5), 4))
    n_p4 = float(len(perms4))  # 120

    # For each (switch_id in {1, 2}, mode in {0, 1, 2, 3}), compute 4 base vectors:
    #   W: root weight (1)
    #   U: uncut(A_k, B_k) * root
    #   QJ: (q + j) * root
    #   H2: h^2 * root, where h = I(w in B_k) - 0.5, so h^2 = (I(w1 in B_k)-0.5)*(I(w2 in B_k)-0.5)
    W = np.zeros((2, 4, num_H))
    U = np.zeros((2, 4, num_H))
    QJ = np.zeros((2, 4, num_H))
    H2 = np.zeros((2, 4, num_H))

    for h_idx, (HA, Hc) in enumerate(graphs):
        for u, v, w1, w2 in perms4:
            if Hc[u] != 0 or Hc[v] not in (1, 2):
                continue
            euv = HA[u][v]
            modes = []
            if euv == 1:
                modes.append(0)
                modes.append(2 if Hc[v] == 1 else 3)
            else:
                modes.append(1)

            c1, c2 = Hc[w1], Hc[w2]
            ew = HA[w1][w2]
            is_qj = 0.5 if (ew and ((c1 == 0 and c2 == 0) or (c1 in (1, 2) and c2 in (1, 2)))) else 0.0

            # Membership in B1: (w in X and A[v,w]==1) or (w in Y and A[u,w]==1)
            b1_1 = HA[v][w1] if c1 == 0 else HA[u][w1]
            b1_2 = HA[v][w2] if c2 == 0 else HA[u][w2]
            # Membership in B2: (w in X and A[v,w]==1) or (w in Y and A[u,w]==0)
            b2_1 = HA[v][w1] if c1 == 0 else (1 - HA[u][w1])
            b2_2 = HA[v][w2] if c2 == 0 else (1 - HA[u][w2])

            for sw, (m1, m2) in enumerate(((b1_1, b1_2), (b2_1, b2_2))):
                unc = 0.5 if (ew and (m1 == m2)) else 0.0
                hh = (m1 - 0.5) * (m2 - 0.5)
                for md in modes:
                    W[sw, md, h_idx] += 1.0 / n_p4
                    U[sw, md, h_idx] += unc / n_p4
                    QJ[sw, md, h_idx] += is_qj / n_p4
                    H2[sw, md, h_idx] += hh / n_p4

    mc_list, f_list, g_list = [], [], []
    for sw in range(2):
        for md in range(4):
            mc_list.append(U[sw, md] - QJ[sw, md])
            for lam in lambdas:
                f_vec = U[sw, md] + M_val * lam * W[sw, md] + (M_val / lam) * H2[sw, md]
                g_vec = (2.0 + 4.0 * lam) * W[sw, md] + (8.0 + 4.0 / lam) * H2[sw, md]
                f_list.append(f_vec)
                g_list.append(g_vec)

    print(f'Computed SW1/SW2 exact degree-4 rules: {len(mc_list)} MC + {len(f_list)} ImbFloor in {time.time()-t0:.2f}s', flush=True)
    return np.vstack(mc_list), np.vstack(f_list), np.vstack(g_list), (W, U, QJ, H2)


def main():
    ctx = make_solver_context()
    data = build_3col_flag_algebra(5)
    f_Uv, g_Uv = compute_Uv_rules(data['graphs'])
    ctx['F_base'] = np.vstack([ctx['F_base'], f_Uv])
    ctx['G_base'] = np.vstack([ctx['G_base'], g_Uv])
    dens_basis = build_densify_basis(data['graphs'])

    M = Q(3197, 20000)
    M_val = float(M)
    sw_mc, sw_f, sw_g, (W, U, QJ, H2) = compute_switched_cut_rules(data['graphs'], M_val=M_val)

    # C5 sanity check (with M_c5 = 0.20 since m(C5)=0.20)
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
    p_c5 = blowup_density_vector(5, data['graphs'], adj_c5, col_c5, wt_c5)
    print(f'  C5 sanity min(SW_MC) = {float(np.min(sw_mc @ p_c5)):.3e}')
    if not (float(np.min(sw_mc @ p_c5)) > -1e-12): raise AssertionError('Assertion failed')
    for sw in range(2):
        for md in range(4):
            for lam in (0.015, 0.03, 0.06, 0.12):
                val = (U[sw, md] + 0.20 * lam * W[sw, md] + (0.20 / lam) * H2[sw, md]
                       - 0.02 * ((2.0 + 4.0 * lam) * W[sw, md] + (8.0 + 4.0 / lam) * H2[sw, md])) @ p_c5
                if not (val > -1e-12): raise AssertionError(f'C5 fail sw={sw} md={md} lam={lam}: {val}')
    print('  ALL SW1/SW2 C5 SANITY CHECKS PASSED!', flush=True)

    # Add SW1/SW2 to ctx!
    ctx_sw = dict(ctx)
    ctx_sw['cons'] = dict(ctx['cons'])
    ctx_sw['cons']['MC_mat'] = np.vstack([ctx['cons']['MC_mat'], sw_mc])
    ctx_sw['F_base'] = np.vstack([ctx['F_base'], sw_f])
    ctx_sw['G_base'] = np.vstack([ctx['G_base'], sw_g])

    from solve_3col_n5_round6_densify import check_general_slice

    for c_num in [2449, 2445, 2440, 2432]:
        c_frac = Q(c_num, 100000)
        print(f'\n=== GENERAL BRANCH WITH SW1/SW2 (+DENSIFY) AT c = {c_num}/100000 ===', flush=True)
        for xm in [375, 385, 395, 405, 408, 415, 425, 435]:
            xl, xr = Q(xm, 1000), Q(xm + 1, 1000)
            # First test WITHOUT q+j slicing (full q+j <= 2/47, m in [0.130, M])!
            sv, info, dt, st = check_general_slice(ctx_sw, dens_basis, c_frac, xl, xr, Q(130, 1000), M, Q(0), Q(2, 47), alphas=())
            verdict = 'KILLED' if sv < -1e-7 else 'SURVIVES'
            print(f'  NO-DENS x=[{float(xl):.3f},{float(xr):.3f}] m=[0.130,M] | s={sv:+.3e} | {verdict:8s} ({dt:.1f}s) | {info}', flush=True)
        # Stop if any survived at 2449 so we can test densification on them
        if c_num == 2449:
            print('\n--- Testing q+j slices WITH densification + SW1/SW2 at x=[0.408, 0.409] ---', flush=True)
            xl, xr = Q(408, 1000), Q(409, 1000)
            slices = [
                (Q(0), Q(1, 25), ()),
                (Q(1, 25), Q(410, 10000), ()),
                (Q(410, 10000), Q(418, 10000), (0.0124, 0.006)),
                (Q(418, 10000), Q(2, 47), (0.0222, 0.011, 0.005)),
            ]
            for ql, qh, als in slices:
                sv, info, dt, st = check_general_slice(ctx_sw, dens_basis, c_frac, xl, xr, Q(130, 1000), M, ql, qh, alphas=als)
                verdict = 'KILLED' if sv < -1e-7 else 'SURVIVES'
                print(f'  DENS+SW q+j=[{float(ql):.5f},{float(qh):.5f}] | s={sv:+.3e} | {verdict:8s} ({dt:.1f}s) | {info}', flush=True)
            break


if __name__ == '__main__':
    main()
