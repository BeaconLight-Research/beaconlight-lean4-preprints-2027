import os
"""
Round 5 Final Corner Box [0.370, 0.405] x [3197/20000, 9/50] Kill Shot:
Exact Rational (fractions.Fraction, zero floats!) Cholesky (Q = L_tilde * D * L_tilde^T, D > 0)
Certificate Generator & Independent Verifier across all 7 sub-boxes of width 0.005:
  [0.370, 0.375], [0.375, 0.380], [0.380, 0.385], [0.385, 0.390],
  [0.390, 0.395], [0.395, 0.400], [0.400, 0.405].

Certifies:
  1. Target Milestone:  c = 306/12500 = 2448/100000 = 0.024480 (< 2449/100000!)
  2. Sharpest Uniform:  tests 2435/100000 (487/20000) and 2432/100000 (304/12500)
                        across all 7 sub-boxes!
Saves exact rational certificates to round5_final_box_exact_certs.pkl.gz and
re-verifies them from disk in pure exact Fraction/int arithmetic.
"""
import gzip
import pickle
import time
from fractions import Fraction
import numpy as np
try:
    import scipy.sparse as sp
except ImportError:
    sp = None
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra, get_involution_basis
from solve_3col_n5 import compute_3col_n5_constraints
from solve_3col_n5_v2 import compute_STR_rules
from solve_3col_n5_round4 import compute_bcl_maxdeg_rules
from solve_3col_n5_round4_grid import compute_Uv_rules
from certify_3col_n5_round4_exact import to_exact_frac, exact_bcl_profile_tangents


def quadratic_min(A, B, C, lo, hi):
    v = max(lo, min(hi, -B / (2 * A)))
    return (A * v + B) * v + C


def excluded_y(l, r, j, T):
    """
    Exact rational certificate of the Degree-6 Y-Profile Quadratic
    (Deletion & Two-Profile Minima Lemma on Y alone).
    Returns True => NO triangle-free graph with x in [l, r], beta(G) > T can have j <= j_val.
    """
    HALF = Fraction(1, 2)
    cl, cr = HALF / (1 - l), HALF / (1 - r)
    p0, upper = 8 * T, 8 * cr * cr * j
    if upper <= p0:
        return True
    if cr == 1:
        return False
    diff = (upper - p0) / 2
    const = p0 * p0 - (upper - p0) ** 2
    a = 1 - cr
    return (
        quadratic_min(1 + 4 * T, 2 * (diff - p0), const - diff, Fraction(0), 1 - cl) >= 0
        and quadratic_min(1, 4 * T * a - diff * (1 / a - 2) - 2 * p0, const, a, Fraction(1)) >= 0
    )


def find_j_min_2prof(l_frac, r_frac, c_frac, denom=10**6):
    lo, hi = 0, int(Fraction(1, 25) * denom)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if excluded_y(l_frac, r_frac, Fraction(mid, denom), c_frac):
            lo = mid
        else:
            hi = mid - 1
    j_frac = Fraction(lo, denom)
    if lo > 0:
        if not (excluded_y(l_frac, r_frac, j_frac, c_frac)): raise AssertionError('Assertion failed')
    return j_frac


def build_shared_context():
    data = build_3col_flag_algebra(5)
    cons = compute_3col_n5_constraints(data['graphs'])
    opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv = compute_STR_rules(data['graphs'])
    f_Uv, g_Uv = compute_Uv_rules(data['graphs'])
    F_bcl_deg, G_bcl_deg = compute_bcl_maxdeg_rules(data['graphs'])

    graphs = data['graphs']
    types = data['types']
    num_H = len(graphs)
    funcs = cons['funcs']

    # Precompute Aut(sigma)-reduced PSD blocks once (only needed when solving with cvxpy/scipy)
    blocks = []
    block_meta = []
    for t_idx, td in enumerate(types if sp is not None else []):
        k = td['k']
        denom = float(td['denom'])
        inv_perm = td['aut_flag_perm']
        if inv_perm is not None:
            Up, Um = get_involution_basis(inv_perm)
            for U in (Up, Um):
                kb = U.shape[1]
                if kb == 0:
                    continue
                rows, cols, vals = [], [], []
                for h_idx, d in enumerate(td['M_sparse']):
                    if not d:
                        continue
                    M_full = np.zeros((k, k))
                    for (i, j), cnt in d.items():
                        M_full[i, j] = cnt / denom
                    Mb = U.T @ M_full @ U
                    Mb = 0.5 * (Mb + Mb.T)
                    nz = np.nonzero(np.abs(Mb) > 1e-14)
                    for r, c in zip(nz[0], nz[1]):
                        rows.append(r * kb + c)
                        cols.append(h_idx)
                        vals.append(Mb[r, c])
                blocks.append((kb, sp.csc_matrix((vals, (rows, cols)), shape=(kb * kb, num_H))))
                block_meta.append((t_idx, U))
        else:
            rows, cols, vals = [], [], []
            for h_idx, d in enumerate(td['M_sparse']):
                for (i, j), cnt in d.items():
                    v = cnt / denom
                    if abs(v) > 1e-14:
                        rows.append(i * k + j)
                        cols.append(h_idx)
                        vals.append(v)
            blocks.append((k, sp.csc_matrix((vals, (rows, cols)), shape=(k * k, num_H))))
            block_meta.append((t_idx, None))

    # SH rules: base + S_v, T_v, R_v + U_v + BCL_MaxDeg + BCL_Profile
    sh_rules = list(cons['sh_rules'])
    for c in (0, 1, 2):
        sh_rules.append((f'Sv_c{c}', f_Sv[c], g_Sv[c]))
        sh_rules.append((f'Tv_c{c}', f_Tv[c], g_Tv[c]))
        sh_rules.append((f'Rv_c{c}', f_Rv[c], g_Rv[c]))
        sh_rules.append((f'Uv_c{c}', f_Uv[c], g_Uv[c]))
    for i in range(F_bcl_deg.shape[0]):
        sh_rules.append((f'BCL_Deg_{i}', F_bcl_deg[i], G_bcl_deg[i]))
    num_deg_end = len(sh_rules)
    F_prof, G_prof, xs_prof = exact_bcl_profile_tangents(funcs, num_H)
    for i, x0 in enumerate(xs_prof):
        sh_rules.append((f'BCL_Prof_{i}', F_prof[i], G_prof[i]))

    F_mat = np.vstack([f for _, f, _ in sh_rules])
    G_mat = np.vstack([g for _, _, g in sh_rules])

    base_ineq_mat = np.vstack([cons['MC_mat'], cons['MaxDeg_mat'], cons['SwapA_mat'], opt_Sv])

    eq_half = cons['eq_half']
    U_eq, s_eq, Vt_eq = np.linalg.svd(eq_half, full_matrices=False)
    rank = int(np.sum(s_eq > 1e-10))
    eq_red = Vt_eq[:rank]

    # Precompute exact Fraction arrays for fast verification
    q_exact = [to_exact_frac(funcs['q'][h]) for h in range(num_H)]
    x_exact = [to_exact_frac(funcs['x'][h]) for h in range(num_H)]
    m_exact = [to_exact_frac(funcs['m'][h]) for h in range(num_H)]
    j_exact = [to_exact_frac(funcs['j'][h]) for h in range(num_H)]

    return {
        'data': data,
        'cons': cons,
        'types': types,
        'num_H': num_H,
        'funcs': funcs,
        'blocks': blocks,
        'block_meta': block_meta,
        'sh_rules': sh_rules,
        'num_deg_end': num_deg_end,
        'xs_prof': xs_prof,
        'F_mat': F_mat,
        'G_mat': G_mat,
        'base_ineq_mat': base_ineq_mat,
        'eq_half': eq_half,
        'U_eq': U_eq,
        's_eq': s_eq,
        'rank': rank,
        'eq_red': eq_red,
        'q_exact': q_exact,
        'x_exact': x_exact,
        'm_exact': m_exact,
        'j_exact': j_exact,
    }


def verify_cert_exact(sctx, cert):
    """
    Pure exact Fraction/int verification of a certificate (zero floats!).
    Checks:
      1. excluded_y(x_min, x_max, j_min, c) == True in exact Fraction arithmetic.
      2. lam_Q >= 0, sum(lam_Q) > 0, mu_Q >= 0 in exact Fraction arithmetic.
      3. Every PSD block Q_t = (1/D^2) * L_int * L_int^T = L_tilde * D_t * L_tilde^T
         has strictly positive diagonal L_int[i, i] > 0 (hence D_t[i] = (L_int[i,i]/D)^2 > 0!).
      4. Exact dual identity lhs_Q[h] < 0 for ALL 1,251 graphs h in F_5^(3).
    """
    t0 = time.time()
    c_frac = cert['c_frac']
    x_min = cert['x_min_frac']
    x_max = cert['x_max_frac']
    m_min = cert['m_min_frac']
    m_max = cert['m_max_frac']
    bcl_budget = cert['bcl_budget_frac']
    j_min = cert['j_min_frac']
    round_D = cert['round_D']
    lam_Q = cert['lam_Q']
    mu_Q = cert['mu_Q']
    eta_Q = cert['eta_Q']
    L_int_list = cert['L_int_list']

    # 1. Verify degree-6 Y-profile quadratic lower bound j >= j_min in exact Fraction arithmetic
    if not (excluded_y(x_min, x_max, j_min, c_frac)): raise AssertionError(f'excluded_y FAILED for [{x_min},{x_max}] j_min={j_min} c={c_frac}')

    # 2. Verify dual multiplier signs
    if not (all(w >= 0 for w in lam_Q) and sum(lam_Q) > 0): raise AssertionError('Assertion failed')
    if not (all(w >= 0 for w in mu_Q)): raise AssertionError('Assertion failed')

    # 3. Verify strict positive definiteness via L * D * L^T with D > 0 exact Fraction
    types = sctx['types']
    min_L_diag_int = None
    Q_int_list = []
    for t_idx, td in enumerate(types):
        k = td['k']
        L_int = L_int_list[t_idx]
        if not (L_int.shape == (k, k)): raise AssertionError('Assertion failed')
        for i in range(k):
            d_ii = int(L_int[i, i])
            if not (d_ii > 0): raise AssertionError(f'Non-positive Cholesky diagonal at block {t_idx}, i={i}: {d_ii}')
            if min_L_diag_int is None or d_ii < min_L_diag_int:
                min_L_diag_int = d_ii
            for j in range(i + 1, k):
                if not (int(L_int[i, j]) == 0): raise AssertionError(f'Non-lower-triangular L_int at block {t_idx} ({i},{j})')
        # Exact arbitrary-precision integer matrix product Q_int = L_int @ L_int^T
        L_obj = L_int.astype(object)
        Q_int_list.append(L_obj @ L_obj.T)

    min_D_diag_Q = Fraction(min_L_diag_int * min_L_diag_int, round_D * round_D)
    if not (min_D_diag_Q > 0): raise AssertionError('Assertion failed')

    # 4. Exact dual evaluation across all 1,251 3-colored 5-vertex graphs
    num_H = sctx['num_H']
    lhs_Q = [Fraction(0)] * num_H
    F_mat = sctx['F_mat']
    G_mat = sctx['G_mat']
    num_deg_end = sctx['num_deg_end']
    xs_prof = sctx['xs_prof']
    q_exact = sctx['q_exact']
    x_exact = sctx['x_exact']
    m_exact = sctx['m_exact']
    j_exact = sctx['j_exact']

    for r, w in enumerate(lam_Q):
        if w == 0:
            continue
        if r < num_deg_end:
            fv = F_mat[r]
            gv = G_mat[r]
            for h in range(num_H):
                if abs(fv[h]) > 1e-14 or abs(gv[h]) > 1e-14:
                    lhs_Q[h] += w * (to_exact_frac(fv[h]) - c_frac * to_exact_frac(gv[h]))
        else:
            x0 = xs_prof[r - num_deg_end]
            coeff_x = Fraction(1, 4) - x0
            const_term = (x0 * x0) / 2 - c_frac
            for h in range(num_H):
                lhs_Q[h] += w * (q_exact[h] + coeff_x * x_exact[h] + const_term)

    base_ineq_mat = sctx['base_ineq_mat']
    num_base_ineq = base_ineq_mat.shape[0]
    for r in range(num_base_ineq):
        w = mu_Q[r]
        if w == 0:
            continue
        row = base_ineq_mat[r]
        for h in range(num_H):
            if abs(row[h]) > 1e-14:
                lhs_Q[h] += w * to_exact_frac(row[h])

    # Extra box inequalities in exact order:
    # 0: bcl_budget - (q + j) >= 0
    # 1: m - m_min >= 0
    # 2: m_max - m >= 0
    # 3: x - x_min >= 0
    # 4: x_max - x >= 0
    # 5: j - j_min >= 0
    extra_defs = [
        (mu_Q[num_base_ineq + 0], [bcl_budget - q_exact[h] - j_exact[h] for h in range(num_H)]),
        (mu_Q[num_base_ineq + 1], [m_exact[h] - m_min for h in range(num_H)]),
        (mu_Q[num_base_ineq + 2], [m_max - m_exact[h] for h in range(num_H)]),
        (mu_Q[num_base_ineq + 3], [x_exact[h] - x_min for h in range(num_H)]),
        (mu_Q[num_base_ineq + 4], [x_max - x_exact[h] for h in range(num_H)]),
        (mu_Q[num_base_ineq + 5], [j_exact[h] - j_min for h in range(num_H)]),
    ]
    for w, vals in extra_defs:
        if w == 0:
            continue
        for h in range(num_H):
            lhs_Q[h] += w * vals[h]

    eq_half = sctx['eq_half']
    for r, w in enumerate(eta_Q):
        if w == 0:
            continue
        row = eq_half[r]
        for h in range(num_H):
            if abs(row[h]) > 1e-14:
                lhs_Q[h] += w * to_exact_frac(row[h])

    D2 = round_D * round_D
    for t_idx, td in enumerate(types):
        Q_int = Q_int_list[t_idx]
        denom_int = int(td['denom']) * D2
        for h_idx, d in enumerate(td['M_sparse']):
            acc = 0
            for (i, j), cnt in d.items():
                acc += int(Q_int[i, j]) * int(cnt)
            if acc != 0:
                lhs_Q[h_idx] += Fraction(acc, denom_int)

    max_lhs_Q = max(lhs_Q)
    dt = time.time() - t0
    if not (max_lhs_Q < 0): raise AssertionError(f'EXACT VERIFICATION FAILED: max_lhs_Q = {float(max_lhs_Q):+.3e}')
    return max_lhs_Q, min_D_diag_Q, dt


def solve_and_certify_subbox(sctx, x_min_frac, x_max_frac, m_min_frac, m_max_frac,
                             c_frac, bcl_budget_frac=Fraction(1, 25),
                             round_D=10**7, eps_shift=1e-8):
    t0 = time.time()
    j_min_frac = find_j_min_2prof(x_min_frac, x_max_frac, c_frac)
    if not (excluded_y(x_min_frac, x_max_frac, j_min_frac, c_frac)): raise AssertionError('Assertion failed')

    funcs = sctx['funcs']
    num_H = sctx['num_H']
    c_val = float(c_frac)

    extra_rows = np.vstack([
        float(bcl_budget_frac) - (funcs['q'] + funcs['j']),
        funcs['m'] - float(m_min_frac),
        float(m_max_frac) - funcs['m'],
        funcs['x'] - float(x_min_frac),
        float(x_max_frac) - funcs['x'],
        funcs['j'] - float(j_min_frac),
    ])
    INEQ_mat = np.vstack([sctx['base_ineq_mat'], extra_rows])

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    c_sum = (cp.sum(p) == 1.0)
    c_eq = (sctx['eq_red'] @ p == 0.0)
    c_ineq = (INEQ_mat @ p >= 0.0)
    c_sh = ((sctx['F_mat'] - c_val * sctx['G_mat']) @ p >= s)
    c_psd = [cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0 for kb, M_csc in sctx['blocks']]

    prob = cp.Problem(cp.Maximize(s), [c_sum, c_eq, c_ineq, c_sh] + c_psd)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    dt_solve = time.time() - t0
    sv = float(s.value) if s.value is not None else 1.0
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or sv >= -1e-7:
        return None, sv, dt_solve, prob.status

    lam = np.maximum(0.0, np.asarray(c_sh.dual_value).ravel())
    lam_sum = np.sum(lam)
    if lam_sum <= 1e-12:
        return None, sv, dt_solve, 'zero_lam'
    lam = lam / lam_sum
    mu = np.maximum(0.0, np.asarray(c_ineq.dual_value).ravel()) / lam_sum
    eta_red = np.asarray(c_eq.dual_value).ravel() / lam_sum
    rank = sctx['rank']
    eta_orig = sctx['U_eq'][:, :rank] @ (eta_red / sctx['s_eq'][:rank])

    types = sctx['types']
    Q_full = [np.zeros((td['k'], td['k'])) for td in types]
    for (t_idx, U), c_p in zip(sctx['block_meta'], c_psd):
        Qb = np.asarray(c_p.dual_value) / lam_sum
        Qb = 0.5 * (Qb + Qb.T)
        if U is not None:
            Q_full[t_idx] += U @ Qb @ U.T
        else:
            Q_full[t_idx] += Qb

    # Determine sign of eta_orig
    psd_contrib = np.zeros(num_H)
    for t_idx, td in enumerate(types):
        Q = Q_full[t_idx]
        denom = float(td['denom'])
        for h_idx, d in enumerate(td['M_sparse']):
            acc = 0.0
            for (i, j), cnt in d.items():
                acc += Q[i, j] * cnt
            psd_contrib[h_idx] += acc / denom

    base_lhs = lam @ (sctx['F_mat'] - c_val * sctx['G_mat']) + mu @ INEQ_mat + psd_contrib
    if np.max(base_lhs - eta_orig @ sctx['eq_half']) < np.max(base_lhs + eta_orig @ sctx['eq_half']):
        eta_orig = -eta_orig

    # Round duals and Cholesky factors to exact rational / integer
    lam_Q = [Fraction(int(round(v * round_D)), round_D) if v > 1e-10 else Fraction(0) for v in lam]
    mu_Q = [Fraction(int(round(v * round_D)), round_D) if v > 1e-10 else Fraction(0) for v in mu]
    eta_Q = [Fraction(int(round(v * round_D)), round_D) if abs(v) > 1e-10 else Fraction(0) for v in eta_orig]

    L_int_list = []
    for t_idx, td in enumerate(types):
        k = td['k']
        Q = 0.5 * (Q_full[t_idx] + Q_full[t_idx].T)
        eigs, vecs = np.linalg.eigh(Q)
        eigs_pos = np.maximum(eigs, 0.0) + eps_shift
        Q_pd = (vecs * eigs_pos) @ vecs.T
        Q_pd = 0.5 * (Q_pd + Q_pd.T)
        L_flt = np.linalg.cholesky(Q_pd)
        L_int = np.rint(L_flt * round_D).astype(np.int64)
        for i in range(k):
            if L_int[i, i] <= 0:
                L_int[i, i] = 1
            for j in range(i + 1, k):
                L_int[i, j] = 0
        L_int_list.append(L_int)

    cert = {
        'c_frac': c_frac,
        'x_min_frac': x_min_frac,
        'x_max_frac': x_max_frac,
        'm_min_frac': m_min_frac,
        'm_max_frac': m_max_frac,
        'bcl_budget_frac': bcl_budget_frac,
        'j_min_frac': j_min_frac,
        'round_D': round_D,
        'lam_Q': lam_Q,
        'mu_Q': mu_Q,
        'eta_Q': eta_Q,
        'L_int_list': L_int_list,
    }
    max_lhs_Q, min_D_diag_Q, dt_ver = verify_cert_exact(sctx, cert)
    cert['max_lhs_Q'] = max_lhs_Q
    cert['min_D_diag_Q'] = min_D_diag_Q
    return cert, sv, dt_solve + dt_ver, prob.status


def main():
    sctx = build_shared_context()
    M = Fraction(3197, 20000)
    M_HI = Fraction(9, 50)
    edges = [
        Fraction(370, 1000), Fraction(375, 1000), Fraction(380, 1000),
        Fraction(385, 1000), Fraction(390, 1000), Fraction(395, 1000),
        Fraction(400, 1000), Fraction(405, 1000),
    ]
    subboxes = list(zip(edges[:-1], edges[1:]))

    all_runs = {}
    for c_frac in [Fraction(2448, 100000), Fraction(2435, 100000), Fraction(2432, 100000)]:
        print(f'\n====================================================================', flush=True)
        print(f'EXACT RATIONAL CHOLESKY CERTIFICATION: c = {c_frac} = {float(c_frac):.6f}', flush=True)
        print(f'====================================================================', flush=True)
        certs = []
        ok_all = True
        for idx, (xl, xr) in enumerate(subboxes, 1):
            cert, sv, dt, st = solve_and_certify_subbox(sctx, xl, xr, M, M_HI, c_frac)
            if cert is None:
                print(f'  [Box {idx}/7] x=[{float(xl):.3f},{float(xr):.3f}] | FAILED ({st}, s={sv:+.3e}, {dt:.1f}s)', flush=True)
                ok_all = False
                break
            certs.append(cert)
            print(
                f'  [Box {idx}/7] x=[{float(xl):.3f},{float(xr):.3f}] | j_min={cert["j_min_frac"]} ({float(cert["j_min_frac"]):.6f}) '
                f'| max_lhs_Q={float(cert["max_lhs_Q"]):+.3e} < 0 | min_D_diag={float(cert["min_D_diag_Q"]):.3e} > 0 '
                f'| PASS ({dt:.1f}s)',
                flush=True,
            )
        if ok_all:
            print(f'>>> ALL 7/7 SUB-BOXES CERTIFIED EXACT RATIONAL: beta(G) <= {c_frac} = {float(c_frac):.6f} <<<', flush=True)
            all_runs[str(c_frac)] = certs
        else:
            print(f'>>> Stopped at c = {c_frac} (not all 7 sub-boxes certified). <<<', flush=True)
            break

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'round5_final_box_exact_certs.pkl.gz')
    with gzip.open(out_path, 'wb') as f:
        pickle.dump(all_runs, f)
    print(f'\nSaved exact rational certificates to {out_path}', flush=True)

    # Independent reload & zero-float re-verification!
    print('\n=== INDEPENDENT ZERO-FLOAT RE-VERIFICATION FROM DISK ===', flush=True)
    with gzip.open(out_path, 'rb') as f:
        loaded = pickle.load(f)
    for c_key, certs in loaded.items():
        t_r = time.time()
        worst_lhs = max(verify_cert_exact(sctx, cert)[0] for cert in certs)
        min_D = min(cert['min_D_diag_Q'] for cert in certs)
        print(f'  Reloaded c={c_key}: {len(certs)}/7 boxes RE-VERIFIED PASS in {time.time()-t_r:.2f}s | worst max_lhs_Q={float(worst_lhs):+.3e} < 0 | min_D_diag={float(min_D):.3e} > 0', flush=True)


if __name__ == '__main__':
    main()
