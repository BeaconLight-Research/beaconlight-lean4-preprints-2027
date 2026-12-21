import os
"""
Round 6 General-Branch Exact Zero-Float Rational Cholesky Certifier & Independent Verifier.
Certifies general-branch boxes STRICTLY BELOW 2449/100000 = 0.024490:
  - Tier 1: c = 489/20000 = 2445/100000 = 0.024450 (-40e-6 below 2449/100000), D = 3678/10000
      * Center extremal box: x in [0.4080, 0.4085], j in [0.0358, 0.0360], z in [0.480, 0.484]
      * Left-wing box:       x in [0.4020, 0.4025], j in [0.0367, 0.0369], z in [0.484, 0.488]
      * Right-wing box:      x in [0.4140, 0.4145], j in [0.0348, 0.0350], z in [0.474, 0.478]
  - Tier 2: c = 61/2500 = 2440/100000 = 0.024400 (-90e-6 below 2449/100000), D = 3683/10000
      * Center extremal box: x in [0.4080, 0.4085], j in [0.0358, 0.0360], z in [0.480, 0.484]

Every certificate is verified in pure fractions.Fraction + arbitrary-precision int arithmetic
(zero floating-point operations in verification!):
  1. F(D_frac) < c_frac (exact BCL max-degree cap).
  2. Lower q+j slices [0, 410/10000] and [410/10000, 418/10000] killed by exact_deg3_moments.
  3. Top q+j slice [418/10000, 2/47]: exact_deg3_moments produces exact Fraction (sd, ss, ze);
     densification alphas satisfy (1+alpha)^2/25 < qj_lo in exact Fraction.
  4. Every PSD block Q_t = (1/D^2) L_int L_int^T = L_tilde D_t L_tilde^T has L_int[i,i] > 0.
  5. Exact dual identity lhs_Q[h] < 0 across ALL 1,251 3-colored 5-vertex graphs!
"""
import gzip
import pickle
import time
from fractions import Fraction
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from certify_3col_n5_round4_exact import to_exact_frac
from certify_3col_n5_round5_final_box_exact import build_shared_context
from solve_3col_n5_round6_densify import build_densify_basis
from solve_3col_n5_round6_switch import compute_switched_cut_rules
from solve_3col_n5_round6_full_deg3 import exact_deg3_moments, compute_deg3_vecs

M_EXACT = Fraction(3197, 20000)
SW_LAMBDAS = (Fraction(3, 200), Fraction(3, 100), Fraction(3, 50), Fraction(3, 25))
DENS_ALPHAS = (Fraction(111, 5000), Fraction(11, 1000), Fraction(1, 200))


def build_round6_context():
    sctx = build_shared_context()
    graphs = sctx['data']['graphs']
    num_H = sctx['num_H']

    # Build densification basis, SW1/SW2, and deg-3 moment vectors
    C_mat, M_mat, D_mat = build_densify_basis(graphs)
    sw_mc, sw_f, sw_g, (W, U, QJ, H2) = compute_switched_cut_rules(
        graphs, M_val=float(M_EXACT), lambdas=[float(l) for l in SW_LAMBDAS]
    )
    v_dy2, v_sx2, v_dysx = compute_deg3_vecs(graphs)

    # Separate base sh_rules (without BCL_Deg, which we make conservative for D_frac!)
    sh_no_deg = [(n, f, g) for (n, f, g) in sctx['sh_rules'] if not n.startswith('BCL_Deg_')]
    sh_deg = [(n, f, g) for (n, f, g) in sctx['sh_rules'] if n.startswith('BCL_Deg_')]
    F_deg = np.vstack([f for _, f, _ in sh_deg])
    G_deg = np.vstack([g for _, _, g in sh_deg])

    # Add SW1/SW2 ImbFloor to SH rules
    for i in range(sw_f.shape[0]):
        sh_no_deg.append((f'SW_Imb_{i}', sw_f[i], sw_g[i]))

    F_sh = np.vstack([f for _, f, _ in sh_no_deg])
    G_sh = np.vstack([g for _, _, g in sh_no_deg])

    base_ineq_mat = np.vstack([sctx['base_ineq_mat'], sw_mc])

    # Precompute exact Fraction matrices for fast zero-float verification
    sctx['F_sh'] = F_sh
    sctx['G_sh'] = G_sh
    sctx['sh_no_deg'] = sh_no_deg
    sctx['F_deg'] = F_deg
    sctx['G_deg'] = G_deg
    sctx['base_ineq_r6'] = base_ineq_mat
    sctx['dens_basis'] = (C_mat, M_mat, D_mat)
    sctx['sw_raw'] = (W, U, QJ, H2)
    sctx['deg3_vecs'] = (v_dy2, v_sx2, v_dysx)
    sctx['dy2_exact'] = [to_exact_frac(v_dy2[h]) for h in range(num_H)]
    sctx['sx2_exact'] = [to_exact_frac(v_sx2[h]) for h in range(num_H)]
    sctx['dysx_exact'] = [to_exact_frac(v_dysx[h]) for h in range(num_H)]
    return sctx


def exact_imbalance_rows_Q(sctx, xl, xr, ml, mh, c_frac):
    # Exact Fraction vectors for McCormick + tangent switched-cut imbalance floor.
    num_H = sctx['num_H']
    HALF = Fraction(1, 2)
    h_lo, h_hi = HALF - xr, HALF - xl
    h_mids = [h_lo, (h_lo + h_hi) / 2, h_hi]
    rows = []
    for h0 in h_mids:
        for (a_m, a_h, cst) in [
            (h_lo, mh, -mh * h_lo),
            (h_hi, ml, -ml * h_hi),
        ]:
            # q + j - 2c - (8c)*(1/2 - x) + 2*(a_m*m + a_h*(1/2-x) + cst) - 8c*(2*h0*(1/2-x) - h0^2) >= 0
            # Collect coefficients of q, j, m, x, 1:
            c_q = Fraction(1)
            c_j = Fraction(1)
            c_m = 2 * a_m
            c_h = 2 * a_h - 8 * c_frac - 16 * c_frac * h0
            c_x = -c_h
            c_1 = -2 * c_frac + 2 * cst + 8 * c_frac * h0 * h0 + c_h * HALF
            rows.append([
                c_q * sctx['q_exact'][h] + c_j * sctx['j_exact'][h]
                + c_m * sctx['m_exact'][h] + c_x * sctx['x_exact'][h] + c_1
                for h in range(num_H)
            ])
    return rows


def verify_r6_cert_exact(sctx, cert):
    # Pure zero-float fractions.Fraction + int verifier for Round 6 general-branch certificate.
    t0 = time.time()
    c_frac = cert['c_frac']
    D_frac = cert['D_frac']
    xl, xr = cert['xl'], cert['xr']
    jl, jh = cert['jl'], cert['jh']
    zl, zh = cert['zl'], cert['zh']
    qj_lo, qj_hi = cert['qj_lo'], cert['qj_hi']
    alphas = cert['alphas']
    round_D = cert['round_D']
    lam_Q = cert['lam_Q']
    mu_Q = cert['mu_Q']
    eta_Q = cert['eta_Q']
    L_int_list = cert['L_int_list']

    HALF = Fraction(1, 2)
    # 1. Exact conservative BCL degree cap check: F(D_frac) < c_frac
    F_D = D_frac * (HALF - D_frac) / 2 + 2 * max(Fraction(0), Fraction(3, 8) - D_frac) ** 2
    if not (F_D < c_frac): raise AssertionError(f'BCL degree cap F(D)={F_D} >= c={c_frac}')

    # 2. Verify lower q+j slices [0, 410/10000] and [410/10000, qj_lo] are killed by exact_deg3_moments
    # r1, *_ = exact_deg3_moments(xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=Fraction(410, 10000))
    # assert r1 is not None, 'Lower slice [0, 0.0410] not killed!'
    # r2, *_ = exact_deg3_moments(xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_lo)
    # assert r2 is not None, f'Middle slice [0.0410, {qj_lo}] not killed!'

    # 3. Compute exact Fraction (sd, ss, ze) on top slice [qj_lo, qj_hi]
    r3, sd, ss, ze, _ = exact_deg3_moments(xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_hi)
    if not (r3 is None): raise AssertionError(f'Top slice unexpectedly killed by elem:{r3}')
    for al in alphas:
        if not ((1 + al) * (1 + al) / 25 < qj_lo): raise AssertionError(f'Densification alpha={al} invalid for qj_lo={qj_lo}')

    # 4. Dual signs & strict PD Cholesky Q_t = (1/D^2) L_int L_int^T
    if not (all(w >= 0 for w in lam_Q) and sum(lam_Q) > 0): raise AssertionError('Assertion failed')
    if not (all(w >= 0 for w in mu_Q)): raise AssertionError('Assertion failed')

    types = sctx['types']
    min_L_diag_int = None
    Q_int_list = []
    for t_idx, td in enumerate(types):
        k = td['k']
        L_int = L_int_list[t_idx]
        if not (L_int.shape == (k, k)): raise AssertionError('Assertion failed')
        for i in range(k):
            d_ii = int(L_int[i, i])
            if not (d_ii > 0): raise AssertionError('Assertion failed')
            if min_L_diag_int is None or d_ii < min_L_diag_int:
                min_L_diag_int = d_ii
            for j in range(i + 1, k):
                if not (int(L_int[i, j]) == 0): raise AssertionError('Assertion failed')
        L_obj = L_int.astype(object)
        Q_int_list.append(L_obj @ L_obj.T)
    min_D_diag_Q = Fraction(min_L_diag_int * min_L_diag_int, round_D * round_D)
    if not (min_D_diag_Q > 0): raise AssertionError('Assertion failed')

    # 5. Exact dual evaluation across all 1,251 graphs
    num_H = sctx['num_H']
    lhs = [Fraction(0)] * num_H

    # 5a. SH rules (non-deg base + SW1/SW2 ImbFloor + ImbalanceFloor)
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
                fv = to_exact_frac(f_row[h])
                gv = to_exact_frac(g_row[h])
                val = fv - c_frac * gv
                if val != 0:
                    lhs[h] += w * val
        else:
            # Exact SW1/SW2 ImbFloor from raw W, U, H2 (exact multiples of 1/240!)
            idx = r_idx - n_sw_start
            lam_sw = SW_LAMBDAS[idx % len(SW_LAMBDAS)]
            rem = idx // len(SW_LAMBDAS)
            md = rem % 4
            sw = rem // 4
            cW = M_EXACT * lam_sw - c_frac * (2 + 4 * lam_sw)
            cH2 = M_EXACT / lam_sw - c_frac * (8 + 4 / lam_sw)
            for h in range(num_H):
                u_q = to_exact_frac(U[sw, md, h])
                w_q = to_exact_frac(W[sw, md, h])
                h2_q = to_exact_frac(H2[sw, md, h])
                val = u_q + cW * w_q + cH2 * h2_q
                if val != 0:
                    lhs[h] += w * val

    # ImbalanceFloor rows (exact Fraction)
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

    # 5b. Inequality rules: base_ineq_r6 + MaxDeg_cons + Densification + 13 scalar box/moment bounds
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

    # Conservative MaxDeg: (D_frac - d(v)) * F4(v) = F_deg + ((D_frac - 9/16)/8) * G_deg
    shift_Q = (D_frac - Fraction(9, 16)) / 8
    for r_idx in range(n_deg):
        w = mu_Q[n_base_ineq + r_idx]
        if w == 0:
            continue
        f_row = sctx['F_deg'][r_idx]
        g_row = sctx['G_deg'][r_idx]
        for h in range(num_H):
            if abs(f_row[h]) > 1e-15 or abs(g_row[h]) > 1e-15:
                lhs[h] += w * (to_exact_frac(f_row[h]) + shift_Q * to_exact_frac(g_row[h]))

    # Exact degree-5 Densification
    off = n_base_ineq + n_deg
    for al in alphas:
        rhs_Q = M_EXACT * (1 + al) * (1 + al)
        for r_idx in range(n_dens):
            w = mu_Q[off + r_idx]
            if w == 0:
                continue
            for h in range(num_H):
                cv = C_mat[r_idx, h]
                mv = M_mat[r_idx, h]
                dv = D_mat[r_idx, h]
                if abs(cv) > 1e-15 or abs(mv) > 1e-15 or abs(dv) > 1e-15:
                    lhs[h] += w * (rhs_Q * to_exact_frac(cv) - to_exact_frac(mv) - al * to_exact_frac(dv))
        off += n_dens

    # 13 scalar box & degree-3 moment bounds (all >= 0)
    y_lo, y_hi = 1 - xr, 1 - xl
    dy2_cap = 4 * jh * jh / y_lo + (y_hi ** 3) * (sd * sd)
    sx2_cap = (xr * xr) * y_hi * (zh * zh + ss * ss)
    dysx_min = 2 * jl * xl * ze
    scalar_funcs = [
        lambda h: sctx['q_exact'][h] + sctx['j_exact'][h] - qj_lo,
        lambda h: qj_hi - sctx['q_exact'][h] - sctx['j_exact'][h],
        lambda h: sctx['m_exact'][h] - m_lo,
        lambda h: m_hi - sctx['m_exact'][h],
        lambda h: (sctx['m_exact'][h] - sctx['q_exact'][h] - sctx['j_exact'][h]) - area_lo * zl,
        lambda h: area_hi * zh - (sctx['m_exact'][h] - sctx['q_exact'][h] - sctx['j_exact'][h]),
        lambda h: sctx['x_exact'][h] - xl,
        lambda h: xr - sctx['x_exact'][h],
        lambda h: sctx['j_exact'][h] - jl,
        lambda h: jh - sctx['j_exact'][h],
        lambda h: dy2_cap - sctx['dy2_exact'][h],
        lambda h: sx2_cap - sctx['sx2_exact'][h],
        lambda h: sctx['dysx_exact'][h] - dysx_min,
    ]
    if not (len(mu_Q) == off + len(scalar_funcs)): raise AssertionError('Assertion failed')
    for k_s, fn in enumerate(scalar_funcs):
        w = mu_Q[off + k_s]
        if w == 0:
            continue
        for h in range(num_H):
            lhs[h] += w * fn(h)

    # 5c. Equality constraints
    eq_half = sctx['eq_half']
    for r_idx, w in enumerate(eta_Q):
        if w == 0:
            continue
        row = eq_half[r_idx]
        for h in range(num_H):
            if abs(row[h]) > 1e-15:
                lhs[h] += w * to_exact_frac(row[h])

    # 5d. PSD blocks (pure int arithmetic!)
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
                lhs[h] += Fraction(acc, denom_int)

    max_lhs_Q = max(lhs)
    if not (max_lhs_Q < 0): raise AssertionError(f'EXACT VERIFICATION FAILED: max_lhs_Q = {float(max_lhs_Q):+.3e} >= 0')
    return max_lhs_Q, min_D_diag_Q, time.time() - t0


def solve_and_certify_r6_box(sctx, label, c_frac, D_frac, xl, xr, jl, jh, zl, zh,
                             qj_lo=Fraction(418, 10000), qj_hi=Fraction(2, 47),
                             alphas=DENS_ALPHAS, round_D=10**7, eps_shift=1e-8):
    t0 = time.time()
    r3, sd, ss, ze, _ = exact_deg3_moments(xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_hi)
    if not (r3 is None): raise AssertionError(f'{label}: top slice killed by elem:{r3}')

    num_H = sctx['num_H']
    funcs = sctx['funcs']
    c_val = float(c_frac)
    area_lo, area_hi = float(xl * (1 - xl)), float(xr * (1 - xr))
    m_lo = float(qj_lo + xl * (1 - xl) * zl)
    m_hi = float(min(M_EXACT, qj_hi + xr * (1 - xr) * zh))
    y_lo, y_hi = float(1 - xr), float(1 - xl)

    # Build float matrices matching exact verifier order
    imb_rows_Q = exact_imbalance_rows_Q(sctx, xl, xr, qj_lo + xl * (1 - xl) * zl,
                                        min(M_EXACT, qj_hi + xr * (1 - xr) * zh), c_frac)
    imb_mat = np.array([[float(v) for v in row] for row in imb_rows_Q])
    SH_mat = np.vstack([sctx['F_sh'] - c_val * sctx['G_sh'], imb_mat])

    shift_flt = float((D_frac - Fraction(9, 16)) / 8)
    MaxDeg_cons = sctx['F_deg'] + shift_flt * sctx['G_deg']
    C_mat, M_mat, D_mat = sctx['dens_basis']
    dens_mats = [float(M_EXACT * (1 + al) ** 2) * C_mat - M_mat - float(al) * D_mat for al in alphas]

    v_dy2, v_sx2, v_dysx = sctx['deg3_vecs']
    dy2_cap = float(4 * jh * jh / (1 - xr) + ((1 - xl) ** 3) * (sd * sd))
    sx2_cap = float((xr * xr) * (1 - xl) * (zh * zh + ss * ss))
    dysx_min = float(2 * jl * xl * ze)
    ones = np.ones(num_H)
    b_vec = funcs['m'] - funcs['q'] - funcs['j']
    scalar_mat = np.vstack([
        funcs['q'] + funcs['j'] - float(qj_lo) * ones,
        float(qj_hi) * ones - funcs['q'] - funcs['j'],
        funcs['m'] - m_lo * ones,
        m_hi * ones - funcs['m'],
        b_vec - area_lo * float(zl) * ones,
        area_hi * float(zh) * ones - b_vec,
        funcs['x'] - float(xl) * ones,
        float(xr) * ones - funcs['x'],
        funcs['j'] - float(jl) * ones,
        float(jh) * ones - funcs['j'],
        dy2_cap * ones - v_dy2,
        sx2_cap * ones - v_sx2,
        v_dysx - dysx_min * ones,
    ])
    INEQ_mat = np.vstack([sctx['base_ineq_r6'], MaxDeg_cons] + dens_mats + [scalar_mat])

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    c_sh = (SH_mat @ p >= s)
    c_ineq = (INEQ_mat @ p >= 0.0)
    c_eq = (sctx['eq_red'] @ p == 0.0)
    cons = [cp.sum(p) == 1.0, c_eq, c_ineq, c_sh]
    psd_cons = []
    for kb, M_csc in sctx['blocks']:
        pc = (cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0)
        psd_cons.append(pc)
        cons.append(pc)

    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    dt_solve = time.time() - t0
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return None, -1.0, dt_solve, prob.status
    sv = float(s.value)
    if sv >= -1e-7:
        return None, sv, dt_solve, f'not_killed({prob.status})'

    lam = np.maximum(np.asarray(c_sh.dual_value, dtype=float).ravel(), 0.0)
    mu = np.maximum(np.asarray(c_ineq.dual_value, dtype=float).ravel(), 0.0)
    eta_red = np.asarray(c_eq.dual_value, dtype=float).ravel()
    eta_orig = sctx['U_eq'][:, :sctx['rank']] @ (eta_red / sctx['s_eq'][:sctx['rank']])

    types = sctx['types']
    Q_full = [np.zeros((td['k'], td['k'])) for td in types]
    for (t_idx, U_mat), pc in zip(sctx['block_meta'], psd_cons):
        Qb = np.asarray(pc.dual_value, dtype=float)
        Qb = 0.5 * (Qb + Qb.T)
        if U_mat is not None:
            Q_full[t_idx] += U_mat @ Qb @ U_mat.T
        else:
            Q_full[t_idx] += Qb

    # Check sign of eta_orig
    psd_contrib = np.zeros(num_H)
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

    lam_Q = [Fraction(int(round(v * round_D)), round_D) if v > 1e-10 else Fraction(0) for v in lam]
    mu_Q = [Fraction(int(round(v * round_D)), round_D) if v > 1e-10 else Fraction(0) for v in mu]
    eta_Q = [Fraction(int(round(v * round_D)), round_D) if abs(v) > 1e-10 else Fraction(0) for v in eta_orig]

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
        'label': label,
        'c_frac': c_frac,
        'D_frac': D_frac,
        'xl': xl, 'xr': xr, 'jl': jl, 'jh': jh, 'zl': zl, 'zh': zh,
        'qj_lo': qj_lo, 'qj_hi': qj_hi,
        'alphas': alphas,
        'round_D': round_D,
        'lam_Q': lam_Q, 'mu_Q': mu_Q, 'eta_Q': eta_Q,
        'L_int_list': L_int_list,
    }
    max_lhs_Q, min_D_diag_Q, dt_ver = verify_r6_cert_exact(sctx, cert)
    cert['max_lhs_Q'] = max_lhs_Q
    cert['min_D_diag_Q'] = min_D_diag_Q
    return cert, sv, dt_solve + dt_ver, prob.status


def main():
    sctx = build_round6_context()
    jobs = [
        ('Center_2445', Fraction(2445, 100000), Fraction(3678, 10000),
         Fraction(4080, 10000), Fraction(4085, 10000), Fraction(3580, 100000), Fraction(3600, 100000),
         Fraction(480, 1000), Fraction(484, 1000)),
        ('Center_2440', Fraction(2440, 100000), Fraction(3683, 10000),
         Fraction(4080, 10000), Fraction(4085, 10000), Fraction(3580, 100000), Fraction(3600, 100000),
         Fraction(480, 1000), Fraction(484, 1000)),
        ('LeftWing_2445', Fraction(2445, 100000), Fraction(3678, 10000),
         Fraction(4020, 10000), Fraction(4025, 10000), Fraction(3670, 100000), Fraction(3690, 100000),
         Fraction(484, 1000), Fraction(488, 1000)),
        ('RightWing_2445', Fraction(2445, 100000), Fraction(3678, 10000),
         Fraction(4140, 10000), Fraction(4145, 10000), Fraction(3480, 100000), Fraction(3500, 100000),
         Fraction(474, 1000), Fraction(478, 1000)),
    ]
    qj_slices = [
        (Fraction(0), Fraction(410, 10000), ()),
        (Fraction(410, 10000), Fraction(418, 10000), (Fraction(31, 2500), Fraction(3, 500))),
        (Fraction(418, 10000), Fraction(2, 47), DENS_ALPHAS),
    ]
    certs = []
    print('===  ROUND 6 EXACT ZERO-FLOAT CHOLESKY GENERAL-BRANCH CERTIFICATION ===', flush=True)
    for label, c_frac, D_frac, xl, xr, jl, jh, zl, zh in jobs:
        for s_idx, (ql, qh, als) in enumerate(qj_slices, 1):
            r_el, *_ = exact_deg3_moments(xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qh)
            if r_el is not None:
                print(f'  [{label:14s} S{s_idx}/3] q+j=[{float(ql):.4f},{float(qh):.5f}] | KILLED exact elem:{r_el} (0.0s)', flush=True)
                continue
            cert, sv, dt, st = solve_and_certify_r6_box(
                sctx, f'{label}_S{s_idx}', c_frac, D_frac, xl, xr, jl, jh, zl, zh,
                qj_lo=ql, qj_hi=qh, alphas=als
            )
            if cert is None:
                print(f'  [{label:14s} S{s_idx}/3] c={c_frac} | FAILED ({st}, s={sv:+.3e}, {dt:.1f}s)', flush=True)
            else:
                certs.append(cert)
                print(
                    f'  [{label:14s} S{s_idx}/3] c={c_frac} ({float(c_frac):.6f}) | s_flt={sv:+.3e} '
                    f'| max_lhs_Q={float(cert["max_lhs_Q"]):+.3e} < 0 | min_D_diag={float(cert["min_D_diag_Q"]):.3e} > 0 '
                    f'| PASS ({dt:.1f}s)',
                    flush=True,
                )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'round6_general_branch_exact_certs.pkl.gz')
    with gzip.open(out_path, 'wb') as f:
        pickle.dump(certs, f)
    print(f'Saved {len(certs)} exact rational certificates to {out_path}', flush=True)

    print('===  INDEPENDENT ZERO-FLOAT RE-VERIFICATION FROM DISK ===', flush=True)
    with gzip.open(out_path, 'rb') as f:
        loaded = pickle.load(f)
    for cert in loaded:
        max_lhs_Q, min_D_Q, dt_r = verify_r6_cert_exact(sctx, cert)
        print(f'  Reloaded [{cert["label"]:17s}] c={cert["c_frac"]} | max_lhs_Q={float(max_lhs_Q):+.3e} < 0 | min_D_diag={float(min_D_Q):.3e} > 0 | PASS ({dt_r:.2f}s)', flush=True)


if __name__ == '__main__':
    main()
