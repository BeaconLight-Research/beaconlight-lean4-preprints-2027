'''
Round 11 Eriksson-Fusion Hard-Slice Certification Benchmark:
1. Sub-ablation of Eriksson Theorem 3 (Asymmetric Diamond) vs Theorem 4 (Mantel-Bip vs Box-Bip) on stuck slice 30 box
2. Dense branch & x<=1/3 check across T = 486..479 / 20000
3. Full branch-and-bound + 100% ZERO-FLOAT Exact Rational (Fraction + int Cholesky) certification
   of the 3 hardest slices (s28, s29, s30) at:
     - T = 486/20000 = 0.024300 (D = 1843/5000)
     - T = 480/20000 = 0.024000 (D = 3708/10000)
   using 3 single-threaded workers (RAM-safe on lab 29 GiB).
'''
import os, sys, time
os.environ['RAYON_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['OPENBLAS_NUM_THREADS'] = '1'
sys.path.insert(0, '/home/drewg/work/erdos128-sdp')
sys.path.insert(0, '/home/drewg/work/erdos128-sdp/r11_eriksson_fusion')

from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
import numpy as np
import cvxpy as cp

import hard_certificate_v2 as hc
from certificate import HALF, I, M
from certify_3col_n5_round7_universal_489 import (
    QJ_SLICES, M_EXACT, SW_LAMBDAS,
    to_exact_frac, convex_u2_over_v_secant, exact_deg3_moments_offset, _get_worker_ctx,
)
from certify_3col_n5_round6_general_exact import exact_imbalance_rows_Q
from eriksson_exact import (
    DK_GRID_Q, LAMS_Q,
    build_eriksson_exact_basis, eriksson_row_specs_and_matrix, accumulate_eriksson_exact_Q,
)

ACTIVE_FAMS = ('up2_E2', 'up2_SW2', 'vise2', 'mc2')
_WORKER_EB = None


def get_worker_ctx_and_eb():
    global _WORKER_EB
    sctx = _get_worker_ctx()
    if _WORKER_EB is None:
        _WORKER_EB = build_eriksson_exact_basis(sctx['data']['graphs'])
    return sctx, _WORKER_EB


def verify_r11_cert_exact(sctx, eb, cert, er_meta):
    '''Pure ZERO-FLOAT fractions.Fraction + arbitrary-precision int verifier for R11 Eriksson-fusion cert.'''
    t0 = time.time()
    c_frac = cert['c_frac']
    D_frac = cert['D_frac']
    xl, xr = cert['xl'], cert['xr']
    jl, jh = cert['jl'], cert['jh']
    zl, zh = cert['zl'], cert['zh']
    low, high = cert['low'], cert['high']
    qj_lo, qj_hi = cert['qj_lo'], cert['qj_hi']
    alphas = cert['alphas']
    round_D = cert['round_D']
    lam_Q = cert['lam_Q']
    mu_Q = cert['mu_Q']
    eta_Q = cert['eta_Q']
    L_int_list = cert['L_int_list']

    F_D = D_frac * (HALF - D_frac) / 2 + 2 * max(F(0), F(3, 8) - D_frac) ** 2
    if not (F_D < c_frac):
        raise ArithmeticError(f'BCL degree cap F(D)={F_D} >= c={c_frac}')

    r3, sd, ss, ze, _ = exact_deg3_moments_offset(
        xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_hi, offset=(low, high)
    )
    if r3 is not None:
        raise ArithmeticError(f'Slice unexpectedly killed by elem:{r3}')
    for al in alphas:
        if not ((1 + al) * (1 + al) / 25 < qj_lo):
            raise ArithmeticError(f'Densification alpha={al} invalid for qj_lo={qj_lo}')

    if not (all(w >= 0 for w in lam_Q) and all(w >= 0 for w in mu_Q) and (sum(lam_Q) + sum(mu_Q)) > 0):
        raise ArithmeticError('Dual weights non-negativity/positivity check failed')

    types = sctx['types']
    min_L_diag_int = None
    Q_int_list = []
    for t_idx, td in enumerate(types):
        k = td['k']
        L_int = L_int_list[t_idx]
        if L_int.shape != (k, k):
            raise ArithmeticError('Cholesky shape mismatch')
        for i in range(k):
            d_ii = int(L_int[i, i])
            if not (d_ii > 0):
                raise ArithmeticError('Non-positive Cholesky diagonal')
            if min_L_diag_int is None or d_ii < min_L_diag_int:
                min_L_diag_int = d_ii
            for j in range(i + 1, k):
                if int(L_int[i, j]) != 0:
                    raise ArithmeticError('Non-zero upper-triangular entry')
        L_obj = L_int.astype(object)
        Q_int_list.append(L_obj @ L_obj.T)
    min_D_diag_Q = F(min_L_diag_int * min_L_diag_int, round_D * round_D)

    num_H = sctx['num_H']
    lhs = [F(0)] * num_H

    # 4a. SH rules
    n_sh_base = sctx['F_sh'].shape[0]
    n_sw_start = n_sh_base - 2 * 4 * len(SW_LAMBDAS)
    W, U, QJ, H2 = sctx['sw_raw']
    for r_idx in range(n_sh_base):
        w = lam_Q[r_idx]
        if w == 0:
            continue
        if r_idx < n_sw_start:
            f_row = sctx['F_sh'][r_idx]
            g_row = sctx['G_sh'][r_idx]
            for h in range(num_H):
                val = to_exact_frac(f_row[h]) - c_frac * to_exact_frac(g_row[h])
                if val != 0:
                    lhs[h] += w * val
        else:
            idx = r_idx - n_sw_start
            lam_sw = SW_LAMBDAS[idx % len(SW_LAMBDAS)]
            rem = idx // len(SW_LAMBDAS)
            md = rem % 4
            sw = rem // 4
            cW = M_EXACT * lam_sw - c_frac * (2 + 4 * lam_sw)
            cH2 = M_EXACT / lam_sw - c_frac * (8 + 4 / lam_sw)
            for h in range(num_H):
                val = (to_exact_frac(U[sw, md, h])
                       + cW * to_exact_frac(W[sw, md, h])
                       + cH2 * to_exact_frac(H2[sw, md, h]))
                if val != 0:
                    lhs[h] += w * val

    area_lo, area_hi = xl * (1 - xl), xr * (1 - xr)
    m_lo = qj_lo + area_lo * zl
    m_hi = min(M_EXACT, qj_hi + area_hi * zh)
    imb_rows = exact_imbalance_rows_Q(sctx, xl, xr, m_lo, m_hi, c_frac)
    for k_i, row_q in enumerate(imb_rows):
        w = lam_Q[n_sh_base + k_i]
        if w == 0:
            continue
        for h in range(num_H):
            if row_q[h] != 0:
                lhs[h] += w * row_q[h]

    # 4b. Inequality rules
    base_ineq = sctx['base_ineq_r6']
    n_base_ineq = base_ineq.shape[0]
    n_deg = sctx['F_deg'].shape[0]
    C_mat, M_mat, D_mat = sctx['dens_basis']
    n_dens = C_mat.shape[0]

    for r_idx in range(n_base_ineq):
        w = mu_Q[r_idx]
        if w == 0:
            continue
        row = base_ineq[r_idx]
        for h in range(num_H):
            if abs(row[h]) > 1e-15:
                lhs[h] += w * to_exact_frac(row[h])

    shift_Q = (D_frac - F(9, 16)) / 8
    for r_idx in range(n_deg):
        w = mu_Q[n_base_ineq + r_idx]
        if w == 0:
            continue
        f_row = sctx['F_deg'][r_idx]
        g_row = sctx['G_deg'][r_idx]
        for h in range(num_H):
            if abs(f_row[h]) > 1e-15 or abs(g_row[h]) > 1e-15:
                lhs[h] += w * (to_exact_frac(f_row[h]) + shift_Q * to_exact_frac(g_row[h]))

    off = n_base_ineq + n_deg
    for al in alphas:
        rhs_Q = M_EXACT * (1 + al) * (1 + al)
        for r_idx in range(n_dens):
            w = mu_Q[off + r_idx]
            if w == 0:
                continue
            for h in range(num_H):
                cv, mv, dv = C_mat[r_idx, h], M_mat[r_idx, h], D_mat[r_idx, h]
                if abs(cv) > 1e-15 or abs(mv) > 1e-15 or abs(dv) > 1e-15:
                    lhs[h] += w * (rhs_Q * to_exact_frac(cv) - to_exact_frac(mv) - al * to_exact_frac(dv))
        off += n_dens

    y_lo, y_hi = 1 - xr, 1 - xl
    bl, bh = area_lo * zl, area_hi * zh
    Aj, Bj, Cj = convex_u2_over_v_secant(jl, jh, y_lo, y_hi)
    Ab, Bb, Cb = convex_u2_over_v_secant(bl, bh, y_lo, y_hi)
    dy2_var_cap = (y_hi ** 3) * (sd * sd)
    sx2_var_cap = (xr * xr) * y_hi * (ss * ss)
    T_lo, T_hi = c_frac + low, c_frac + high

    q_ex, j_ex, m_ex, x_ex = sctx['q_exact'], sctx['j_exact'], sctx['m_exact'], sctx['x_exact']
    dy2_ex, sx2_ex, dysx_ex = sctx['dy2_exact'], sctx['sx2_exact'], sctx['dysx_exact']

    scalar_funcs = [
        lambda h: q_ex[h] + j_ex[h] - qj_lo,
        lambda h: qj_hi - q_ex[h] - j_ex[h],
        lambda h: m_ex[h] - m_lo,
        lambda h: m_hi - m_ex[h],
        lambda h: (m_ex[h] - q_ex[h] - j_ex[h]) - bl,
        lambda h: bh - (m_ex[h] - q_ex[h] - j_ex[h]),
        lambda h: x_ex[h] - xl,
        lambda h: xr - x_ex[h],
        lambda h: j_ex[h] - jl,
        lambda h: jh - j_ex[h],
        lambda h: 4 * (Aj * j_ex[h] + Bj * (1 - x_ex[h]) + Cj) + dy2_var_cap - dy2_ex[h],
        lambda h: (Ab * (m_ex[h] - q_ex[h] - j_ex[h]) + Bb * (1 - x_ex[h]) + Cb) + sx2_var_cap - sx2_ex[h],
        lambda h: dysx_ex[h] - 2 * ze * (jl * x_ex[h] + xl * j_ex[h] - jl * xl),
        lambda h: dysx_ex[h] - 2 * ze * (jh * x_ex[h] + xr * j_ex[h] - jh * xr),
        lambda h: xl * j_ex[h] + jh * x_ex[h] - xl * jh - T_lo * (1 - x_ex[h]),
        lambda h: xr * j_ex[h] + jl * x_ex[h] - xr * jl - T_lo * (1 - x_ex[h]),
        lambda h: T_hi * (1 - x_ex[h]) - (xl * j_ex[h] + jl * x_ex[h] - xl * jl),
        lambda h: T_hi * (1 - x_ex[h]) - (xr * j_ex[h] + jh * x_ex[h] - xr * jh),
    ]
    for s_idx, fn in enumerate(scalar_funcs):
        w = mu_Q[off + s_idx]
        if w == 0:
            continue
        for h in range(num_H):
            val = fn(h)
            if val != 0:
                lhs[h] += w * val
    off += 18

    # 4b-Eriksson: Exact zero-float Fraction accumulation for Eriksson rows!
    accumulate_eriksson_exact_Q(eb, lhs, mu_Q[off:], er_meta)

    # 4c. Equality rules
    eq_half = sctx['eq_half']
    for r_idx in range(eq_half.shape[0]):
        w = eta_Q[r_idx]
        if w == 0:
            continue
        row = eq_half[r_idx]
        for h in range(num_H):
            if abs(row[h]) > 1e-15:
                lhs[h] += w * to_exact_frac(row[h])

    # 4d. PSD blocks (pure int arithmetic!)
    D2 = round_D * round_D
    for t_idx, td in enumerate(types):
        Q_int = Q_int_list[t_idx]
        denom_int = int(td['denom']) * D2
        for h in range(num_H):
            d = td['M_sparse'][h]
            if not d:
                continue
            acc = 0
            for (i, j), cnt in d.items():
                acc += int(Q_int[i, j]) * int(cnt)
            if acc != 0:
                lhs[h] += F(acc, denom_int)

    max_lhs_Q = max(lhs)
    if not (max_lhs_Q < 0):
        raise ArithmeticError(f'Verification FAILED: max_lhs_Q = {float(max_lhs_Q):+.6e} >= 0')
    return max_lhs_Q, min_D_diag_Q, time.time() - t0


def solve_and_certify_r11(sctx, eb, label, c_frac, D_frac, xl, xr, jl, jh, zl, zh, low, high,
                          qj_lo, qj_hi, alphas, include=ACTIVE_FAMS, dk_grid=DK_GRID_Q,
                          use_bip_theta=True, use_box_Mmax=True, verify_exact=True):
    t0 = time.time()
    r3, sd, ss, ze, _ = exact_deg3_moments_offset(
        xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_hi, offset=(low, high)
    )
    if r3 is not None:
        return 'elem:' + r3, -1.0, time.time() - t0, 'elem'

    area_lo, area_hi = xl * (1 - xl), xr * (1 - xr)
    m_lo = qj_lo + area_lo * zl
    m_hi = min(M_EXACT, qj_hi + area_hi * zh)
    if m_lo > m_hi:
        return 'elem:m_empty', -1.0, time.time() - t0, 'elem'

    y_lo, y_hi = 1 - xr, 1 - xl
    bl, bh = area_lo * zl, area_hi * zh
    Aj, Bj, Cj = convex_u2_over_v_secant(jl, jh, y_lo, y_hi)
    Ab, Bb, Cb = convex_u2_over_v_secant(bl, bh, y_lo, y_hi)

    c = float(c_frac)
    num_H = sctx['num_H']
    funcs = sctx['funcs']
    x_v, y_v, j_v = funcs['x'], 1.0 - funcs['x'], funcs['j']
    q_v, m_v = funcs['q'], funcs['m']
    b_v = m_v - q_v - j_v
    v_dy2, v_sx2, v_dysx = sctx['deg3_vecs']

    imb_rows_Q = exact_imbalance_rows_Q(sctx, xl, xr, m_lo, m_hi, c_frac)
    imb_mat = np.array([[float(v) for v in row] for row in imb_rows_Q], dtype=np.float64)
    SH_mat = np.vstack([sctx['F_sh'] - c * sctx['G_sh'], imb_mat])

    shift_flt = float((D_frac - F(9, 16)) / 8)
    deg_mat = sctx['F_deg'] + shift_flt * sctx['G_deg']
    C_mat, M_mat, D_mat = sctx['dens_basis']
    dens_blocks = [float(M_EXACT * (1 + al) ** 2) * C_mat - M_mat - float(al) * D_mat for al in alphas]

    T_lo, T_hi = float(c_frac + low), float(c_frac + high)
    scalar_mat = np.vstack([
        q_v + j_v - float(qj_lo),
        float(qj_hi) - q_v - j_v,
        m_v - float(m_lo),
        float(m_hi) - m_v,
        b_v - float(bl),
        float(bh) - b_v,
        x_v - float(xl),
        float(xr) - x_v,
        j_v - float(jl),
        float(jh) - j_v,
        4.0 * (float(Aj) * j_v + float(Bj) * y_v + float(Cj)) + float((y_hi ** 3) * sd * sd) - v_dy2,
        (float(Ab) * b_v + float(Bb) * y_v + float(Cb)) + float((xr ** 2) * y_hi * ss * ss) - v_sx2,
        v_dysx - 2.0 * float(ze) * (float(jl) * x_v + float(xl) * j_v - float(jl * xl)),
        v_dysx - 2.0 * float(ze) * (float(jh) * x_v + float(xr) * j_v - float(jh * xr)),
        float(xl) * j_v + float(jh) * x_v - float(xl * jh) - T_lo * y_v,
        float(xr) * j_v + float(jl) * x_v - float(xr * jl) - T_lo * y_v,
        T_hi * y_v - (float(xl) * j_v + float(jl) * x_v - float(xl * jl)),
        T_hi * y_v - (float(xr) * j_v + float(jh) * x_v - float(xr * jh)),
    ])

    er_mat, er_meta = eriksson_row_specs_and_matrix(
        eb, c_frac, m_lo, m_hi, include=include, dk_grid=dk_grid,
        use_bip_theta=use_bip_theta, use_box_Mmax=use_box_Mmax,
    )
    INEQ_mat = np.vstack([sctx['base_ineq_r6'], deg_mat] + dens_blocks + [scalar_mat, er_mat])

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    c_sh = (SH_mat @ p >= s)
    c_ineq = (INEQ_mat @ p >= s)
    c_eq = (sctx['eq_red'] @ p == 0.0)
    c_psd = [cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0 for kb, M_csc in sctx['blocks']]
    prob = cp.Problem(cp.Maximize(s), [cp.sum(p) == 1.0, c_eq, c_sh, c_ineq] + c_psd)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt_solve = time.time() - t0

    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return None, -999.0, dt_solve, prob.status
    sv = float(s.value)
    if sv >= -1e-8:
        return None, sv, dt_solve, prob.status
    if not verify_exact:
        return {'sv': sv}, sv, dt_solve, prob.status

    eps_shift = min(1e-8, abs(sv) / 2000.0)
    round_D = 10**8
    lam = np.maximum(np.asarray(c_sh.dual_value, dtype=np.float64).ravel(), 0.0)
    mu = np.maximum(np.asarray(c_ineq.dual_value, dtype=np.float64).ravel(), 0.0)
    eta_red = np.asarray(c_eq.dual_value, dtype=np.float64).ravel()
    eta_orig = sctx['U_eq'][:, :sctx['rank']] @ (eta_red / sctx['s_eq'][:sctx['rank']])

    types = sctx['types']
    Q_full = [np.zeros((td['k'], td['k'])) for td in types]
    for (t_idx, U_mat), pc in zip(sctx['block_meta'], c_psd):
        Qb = np.asarray(pc.dual_value, dtype=np.float64)
        Qb = 0.5 * (Qb + Qb.T)
        if U_mat is not None:
            Q_full[t_idx] += U_mat @ Qb @ U_mat.T
        else:
            Q_full[t_idx] += Qb

    psd_contrib = np.zeros(num_H, dtype=np.float64)
    for t_idx, td in enumerate(types):
        Qm = Q_full[t_idx]
        denom = float(td['denom'])
        for h_idx, d in enumerate(td['M_sparse']):
            acc = 0.0
            for (i, j), cnt in d.items():
                acc += Qm[i, j] * cnt
            psd_contrib[h_idx] += acc / denom
    base_lhs = lam @ SH_mat + mu @ INEQ_mat + psd_contrib
    if np.max(base_lhs - eta_orig @ sctx['eq_half']) < np.max(base_lhs + eta_orig @ sctx['eq_half']):
        eta_orig = -eta_orig

    lam_Q = [F(int(round(v * round_D)), round_D) if v > 1e-10 else F(0) for v in lam]
    mu_Q = [F(int(round(v * round_D)), round_D) if v > 1e-10 else F(0) for v in mu]
    eta_Q = [F(int(round(v * round_D)), round_D) if abs(v) > 1e-10 else F(0) for v in eta_orig]

    L_int_list = []
    for t_idx, td in enumerate(types):
        k = td['k']
        Qm = 0.5 * (Q_full[t_idx] + Q_full[t_idx].T)
        eigs, vecs = np.linalg.eigh(Qm)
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
        'label': label, 'c_frac': c_frac, 'D_frac': D_frac,
        'xl': xl, 'xr': xr, 'jl': jl, 'jh': jh, 'zl': zl, 'zh': zh,
        'low': low, 'high': high, 'qj_lo': qj_lo, 'qj_hi': qj_hi,
        'alphas': alphas, 'round_D': round_D,
        'lam_Q': lam_Q, 'mu_Q': mu_Q, 'eta_Q': eta_Q, 'L_int_list': L_int_list,
    }
    try:
        max_lhs_Q, min_D_diag_Q, dt_ver = verify_r11_cert_exact(sctx, eb, cert, er_meta)
    except (AssertionError, ArithmeticError):
        return None, sv, time.time() - t0, 'round_fail'
    cert['max_lhs_Q'] = max_lhs_Q
    cert['min_D_diag_Q'] = min_D_diag_Q
    return cert, sv, dt_solve + dt_ver, prob.status


def run_slice_worker(args):
    slice_idx, left, right, T_VAL, D_VAL, start_depth, max_depth = args
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    sctx, eb = get_worker_ctx_and_eb()
    budget = I
    counts = Counter()
    sdp_depths = []
    worst_lhs = None
    n_certs = 0
    t_slice = time.time()
    max_depth_hit = 0

    def visit(l, r, low, high, z, Z, depth):
        nonlocal worst_lhs, n_certs, max_depth_hit
        if depth > max_depth_hit:
            max_depth_hit = depth
        y, Y = 1 - r, 1 - l
        j = max(4 * T_VAL * y * y, (T_VAL + low) * y / r)
        J = min(budget - hc.lower_q(l), (T_VAL + high) * Y / l)
        if j > J:
            counts['budget'] += 1
            return
        low = max(low, l * j / Y - T_VAL)
        high = min(high, r * J / y - T_VAL)
        Z = min(Z, D_VAL / y, (M - j - hc.lower_q(l)) / (l * Y))
        A = (HALF - l) / Y
        num = T_VAL - budget + j - A * A * J
        if num > 0 and l < HALF:
            z = max(z, num / ((HALF - l) * r))
        if z > Z or low > high:
            counts['cross-budget'] += 1
            return
        rule = hc.check_box(l, r, j, J, z, Z, False, True, low, high, degree_cap=D_VAL)
        if rule:
            counts[rule] += 1
            return

        if depth >= start_depth:
            leaf_certs = []
            all_ok = True
            for q_idx, (ql, qh, alphas) in enumerate(QJ_SLICES):
                lbl = f'r11_s{slice_idx:02d}_d{depth}_q{q_idx}'
                res, sv, dt, st = solve_and_certify_r11(
                    sctx, eb, lbl, T_VAL, D_VAL, l, r, j, J, z, Z, low, high, ql, qh, alphas
                )
                if res is None:
                    all_ok = False
                    break
                if isinstance(res, dict):
                    leaf_certs.append(res)
            if all_ok:
                counts['SDP_EXACT'] += 1
                sdp_depths.append(depth)
                n_certs += len(leaf_certs)
                for rc in leaf_certs:
                    wl = rc['max_lhs_Q']
                    if worst_lhs is None or wl > worst_lhs:
                        worst_lhs = wl
                return

        if depth >= max_depth:
            raise RuntimeError(f'MAX_DEPTH {max_depth} hit on slice {slice_idx}: x=[{float(l):.5f},{float(r):.5f}] off=[{float(low):+.5f},{float(high):+.5f}] z=[{float(z):.5f},{float(Z):.5f}]')

        if depth >= start_depth and low < 0 < high:
            visit(l, r, F(0), high, z, Z, depth + 1)
            visit(l, r, low, F(0), z, Z, depth + 1)
            return

        widths = (6 * (r - l), 70 * (high - low), Z - z)
        axis = 0 if r == HALF else widths.index(max(widths))
        box = [l, r, low, high, z, Z]
        idx = 2 * axis
        mid = (box[idx] + box[idx + 1]) / 2
        for end in (1, 0):
            child = box.copy()
            child[idx + end] = mid
            visit(*child, depth + 1)

    visit(left, right, -T_VAL, right * budget / (1 - right) - T_VAL, F(0), F(1), 0)
    return (slice_idx, counts, sdp_depths, n_certs, worst_lhs, max_depth_hit, time.time() - t_slice)


def main():
    sctx, eb = get_worker_ctx_and_eb()
    print(f'Exact int/120 Eriksson basis built in {eb["build_s"]:.2f}s', flush=True)

    # 1. Sub-ablation of up2_E2 + exact zero-float certification on stuck slice 30 box!
    print('\n=== PART 1: THEOREM 3 vs THEOREM 4 SUB-ABLATION + EXACT ZERO-FLOAT CERT ON STUCK SLICE 30 BOX ===', flush=True)
    T0, D0 = F(486, 20000), F(1843, 5000)
    hc.T = T0; hc.D = D0; hc.lower_q.cache_clear()
    xl, xr = F(41145, 100000), F(41179, 100000)
    low, high = F(16, 100000), F(19, 100000)
    zl, zh = F(47242, 100000), F(47538, 100000)
    y, Y = 1 - xr, 1 - xl
    jl = max(4 * T0 * y * y, (T0 + low) * y / xr)
    jh = min(I - hc.lower_q(xl), (T0 + high) * Y / xl)
    low = max(low, xl * jl / Y - T0); high = min(high, xr * jh / y - T0)
    zh = min(zh, D0 / y, (M - jl - hc.lower_q(xl)) / (xl * Y))
    A = (HALF - xl) / Y
    num = T0 - I + jl - A * A * jh
    if num > 0: zl = max(zl, num / ((HALF - xl) * xr))
    ql, qh, als = QJ_SLICES[2]

    for lbl, kw in [
        ('E2 symmetric (delta=kap=0, theta=1)', dict(include=('up2_E2',), dk_grid=((F(0),F(0)),), use_bip_theta=False)),
        ('E2 Thm 3 Diamond (theta=1)',          dict(include=('up2_E2',), dk_grid=DK_GRID_Q, use_bip_theta=False)),
        ('E2 Thm 4 Mantel-Bip (Mmax=1/2-8c)',   dict(include=('up2_E2',), dk_grid=DK_GRID_Q, use_bip_theta=True, use_box_Mmax=False)),
        ('E2 Thm 4 Box-Bip (Mmax=2*m_hi-8c)',   dict(include=('up2_E2',), dk_grid=DK_GRID_Q, use_bip_theta=True, use_box_Mmax=True)),
        ('Lean 4-fam (E2+SW2+vise2+mc2) EXACT', dict(include=ACTIVE_FAMS, dk_grid=DK_GRID_Q, use_bip_theta=True, use_box_Mmax=True)),
    ]:
        res, sv, dt, st = solve_and_certify_r11(
            sctx, eb, lbl, T0, D0, xl, xr, jl, jh, zl, zh, low, high, ql, qh, als, verify_exact=True, **kw
        )
        ex_str = f'EXACT_Q max_lhs={float(res["max_lhs_Q"]):+.3e} min_D={float(res["min_D_diag_Q"]):.2e}' if isinstance(res, dict) else f'FAIL({st})'
        print(f'  {lbl:38s} | s={sv:+.4e} | {ex_str} ({dt:.1f}s)', flush=True)

    # 2. Dense branch & x<=1/3 check across T
    print('\n=== PART 2: DENSE BRANCH (m>=M) & x<=1/3 BOUNDARY CHECK ===', flush=True)
    ends = [F(1, 3) + F(i, 384) for i in range(65)]
    for t_num, d_num in [(486, 3686), (484, 3693), (482, 3701), (480, 3708), (479, 3711)]:
        Tf, Df = F(t_num, 20000), F(d_num, 10000)
        hc.T = Tf; hc.D = Df; hc.lower_q.cache_clear()
        x_ok = (4 * Tf * F(2, 3) ** 2 > I)
        try:
            dc = Counter()
            for l, r in zip(ends, ends[1:]):
                dc.update(hc.shifted_cover((l, r, True, True)))
            dense_str = f'KILLED ({sum(dc.values())} leaves)'
        except Exception as ex:
            dense_str = f'FAILED ({type(ex).__name__}: {str(ex)[:60]})'
        print(f'  T={t_num}/20000 ({float(Tf):.6f}) D={float(Df):.4f} | x<=1/3: {x_ok} | Dense elem: {dense_str}', flush=True)

    # 3. Full Exact-Rational Certification of the 3 Hardest Slices (s28, s29, s30)
    for t_num, d_num, sdepth in [(486, 3686, 3), (480, 3708, 3)]:
        Tf, Df = F(t_num, 20000), F(d_num, 10000)
        print(f'\n=== PART 3: FULL EXACT ZERO-FLOAT CERTIFICATION OF SLICES 28, 29, 30 AT T={t_num}/20000 ({float(Tf):.6f}) ===', flush=True)
        jobs = [(s_i, ends[s_i], ends[s_i + 1], Tf, Df, sdepth, 14) for s_i in (28, 29, 30)]
        t_wave = time.time()
        with ProcessPoolExecutor(max_workers=3) as ex:
            futs = {ex.submit(run_slice_worker, jb): jb[0] for jb in jobs}
            for fut in as_completed(futs):
                s_i = futs[fut]
                try:
                    si, cnt, depths, nc, wl, md, dt = fut.result()
                    d_str = f'min={min(depths)} max={max(depths)}' if depths else 'none'
                    wl_str = f'{float(wl):+.3e}' if wl is not None else 'n/a'
                    print(f'  [KILLED & CERTIFIED] slice {si:2d} | elem={sum(cnt.values())-cnt["SDP_EXACT"]:3d} sdp_leaves={cnt["SDP_EXACT"]:2d} exact_certs={nc:2d} | sdp_depth({d_str}) tree_max_d={md:2d} | worst_lhs_Q={wl_str} ({dt:.1f}s)', flush=True)
                except Exception as exc:
                    print(f'  [FAILED] slice {s_i:2d}: {exc}', flush=True)
        print(f'  Wave T={t_num}/20000 wall time: {time.time()-t_wave:.1f}s', flush=True)


if __name__ == '__main__':
    main()
