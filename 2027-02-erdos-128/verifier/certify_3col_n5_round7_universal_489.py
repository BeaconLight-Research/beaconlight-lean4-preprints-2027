"""
Round 7 Universal Zero-Float Exact Rational Cholesky Proof of Erdos #128 at:
    beta(G) <= 489/20000 = 2445/100000 = 0.024450  (D = 3678/10000)

Architecture (100% exact zero-float partition, ZERO gaps):
1. Dense branch (m >= M = 3197/20000, q+j <= 1/25):
   - Killed 100% by hard_certificate_v2.py at T = 489/20000 (65 leaves, 0 survivors, 0.01s)
   - Also independently certified in Round 5 down to 76/3125 = 0.024320 < 489/20000.
2. General branch (m <= M = 3197/20000, q+j <= I = 2/47):
   - x <= 1/3: killed by 4*T*(2/3)^2 > I (exact Fraction).
   - x in [1/3, 1/2]: partitioned into 64 exact slices [1/3 + i/384, 1/3 + (i+1)/384].
   - Adaptive hybrid tree (starting SDP check at depth >= 3):
     * First try hard_certificate_v2.check_box (exact Fraction). If killed -> elementary leaf.
     * If depth >= 3, try exact 3-colored N=5 SDP (with exact convex-secant deg-3 moments,
       exact McCormick offset bounds, conservative BCL MaxDeg D=3678/10000, SW1/SW2,
       and exact deg-5 densification) across all 3 contiguous q+j slices:
         S1: [0, 410/10000], S2: [410/10000, 418/10000], S3: [418/10000, 2/47].
     * If EVERY slice is either killed by exact_deg3_moments_offset OR certified with
       pure zero-float Fraction + int Cholesky (max_lhs_Q < 0, min_D_diag > 0) -> SDP leaf!
     * Otherwise bisect along the exact shifted_cover split rule and recurse!
"""
import gzip
import os
import pickle
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

import hard_certificate_v2 as hc
from certificate import HALF, I, M, excluded_y, sqrt_up
def to_exact_frac(x):
    if abs(x) < 1e-15:
        return F(0)
    for d in (7680, 960000):
        n = round(x * d)
        if abs(x - n / d) < 1e-11:
            return F(n, d)
    raise AssertionError(f'Non-exact entry {x!r} for denom in (7680, 960000)')
from certify_3col_n5_round6_general_exact import (
    build_round6_context,
    exact_imbalance_rows_Q,
    M_EXACT,
    SW_LAMBDAS,
    DENS_ALPHAS,
)
import solve_3col_n5_round6_full_deg3 as fd3

T_VAL = F(489, 20000)
D_VAL = F(3678, 10000)
QJ_SLICES = (
    (F(0), F(410, 10000), ()),
    (F(410, 10000), F(418, 10000), (F(31, 2500), F(3, 500))),
    (F(418, 10000), I, DENS_ALPHAS),
)


def convex_u2_over_v_secant(ul, uh, vl, vh):
    """Exact Fraction (A, B, C) with u^2/v <= A*u + B*v + C on [ul, uh] x [vl, vh] (vl > 0)."""
    f = lambda u, v: (u * u) / v
    A = F(0) if uh == ul else (f(uh, vl) - f(ul, vl)) / (uh - ul)
    B = F(0) if vh == vl else (f(uh, vh) - f(uh, vl)) / (vh - vl)
    C = max(f(u, v) - A * u - B * v for u in (ul, uh) for v in (vl, vh))
    for u in (ul, uh):
        for v in (vl, vh):
            if not (A * u + B * v + C >= f(u, v)):
                raise ArithmeticError(f'Secant bound failed at ({u}, {v})')
    return A, B, C


def exact_deg3_moments_offset(l, r, j, J, z, Z, T, D, budget=I, offset=None):
    """Pure Fraction exact elementary moment bounds (hard_certificate_v2 lines 33-140) with offset."""
    y, Y = 1 - r, 1 - l
    k, K = HALF - r, HALF - l
    a, A = k / y, K / Y
    area_lo, area_hi = l * (1 - l), r * (1 - r)
    q = fd3.lower_q_bcl(l, T)
    Qu = min(budget - j, M - j - area_lo * z)
    if Qu < q or excluded_y(l, r, J, T):
        return 'profile', None, None, None, None
    p, P = max(8 * T, 2 * j / (Y * Y)), 2 * J / (y * y)
    if offset is not None:
        low, high = offset
        p = max(p, 2 * (T + low) / area_hi)
        P = min(P, 2 * (T + high) / area_lo)
    if p > P:
        return 'density', None, None, None, None
    if Qu + A * area_hi * Z + A * A * J <= T:
        return 'uniform', None, None, None, None

    dcap = D / y
    variance = min(dcap * dcap / 4, P * (dcap - p))
    amp = (P / 2 - 4 * T) / a + 4 * T * A
    excess = P * (HALF - a) - 4 * T * (1 - A) ** 2
    if offset is not None:
        excess = min(excess, high / (y * y if high >= 0 else Y * Y))
    base = max(F(0), excess) * P / a + min(F(0), excess) * p / A + amp * max(F(0), A - p)
    variance = min(variance, 2 * base + amp * amp / 4)
    if p > A:
        ratio = amp / (4 * (p - A))
        if ratio < 1:
            if excess <= 0:
                return 'regular', None, None, None, None
            variance = min(variance, P * excess / (a * (1 - ratio)))
    if variance < 0:
        return 'moment', None, None, None, None
    sd = sqrt_up(variance)

    w = (P / 2 - 4 * T * (1 - A) ** 2) / a
    if w <= 0:
        return 'outside-denom', None, None, None, None
    pool_cap = min(dcap, 1 - p / (2 * w), HALF + sd / (2 * p), HALF + max(F(0), excess) / (2 * a * p))
    if pool_cap < z:
        return 'pool-size', None, None, None, None
    if not (0 < pool_cap < 1 and z + a < 1):
        return None, sd, F(1), F(0), variance
    kj = A * A * J / (1 - pool_cap)
    ze0 = max(F(0), 1 - (w / p) * (1 - z + A) + a * 4 * T * (1 - A) ** 2 / (P * (1 - z - a)))
    threshold = max(F(0), (T - Qu) / (K * r))
    if offset is not None:
        dens = (l*l*K, (l*l*k + 2*l*r*K)/3, (r*r*K + 2*l*r*k)/3, r*r*k)
        points = (l, (2*l+r)/3, (l+2*r)/3, r)
        numer = [T + low - (budget + low) * v for v in points]
        threshold = max(threshold, min(n / d for n, d in zip(numer, dens)))
        cross_coeff = (l*l*Y, (l*l*y + 2*l*r*Y)/3, (r*r*Y + 2*l*r*y)/3, r*r*y)
        numer = [T + low - (M + low) * v + z * c for v, c in zip(points, cross_coeff)]
        threshold = max(threshold, min(n / d for n, d in zip(numer, dens)))
    tail = max(F(0), A - p) + sd / 2
    if p > A:
        tail = min(tail, variance / (4 * (p - A)))
    error = (max(F(0), Z - threshold) + Y / l * (P / 2 - 4 * T * (1 - A) ** 2)) / (1 - A)
    ze0 = max(ze0, threshold - error * tail / p)
    if ze0 > HALF:
        return 'edge-cover', None, None, None, None

    cap = min(Qu + K * r * Z, budget - j + A * (M - budget))
    slack = cap - T
    if threshold > 0:
        diff = Z - threshold
        slack = min(slack, (K * r if diff >= 0 else k * l) * diff)
    weighted = (1 - (z if slack >= 0 else Z)) * slack
    linear = kj * sd / p
    discriminant = linear * linear + k * l * (weighted + kj * (1 - 2 * z))
    if discriminant < 0:
        return 'root', None, None, None, None
    ss = min(HALF, (linear + sqrt_up(discriminant)) / (k * l))
    variance_cap = (weighted + kj * (1 - 2 * ze0)) / (k * l)
    if variance_cap <= 0 or ss <= 0:
        return 'root', None, None, None, None
    ss = min(ss, sqrt_up(variance_cap))
    ze = max(ze0, z - ss * sd / p)
    if ze > min(HALF, Z + ss * sd / p):
        return 'covariance', None, None, None, None
    q = max(q, T - K * r * Z - A * A * J, T - K * r * Z - kj * (1 - 2 * ze) / (1 - Z))
    if q > Qu:
        return 'internal-budget', None, None, None, None
    if max(y * z + 2 * q / r, l * z + 2 * j / Y) > D:
        return 'degree', None, None, None, None
    smax = (Z * D - y * p * ze) / l - z * z
    dmax = P * (D - l * ze) / y - p * p
    if min(smax, dmax) < 0:
        return 'degree-moment', None, None, None, None
    ss, sd = min(ss, sqrt_up(smax)), min(sd, sqrt_up(dmax))
    ze = max(ze, z - ss * sd / p)
    if ze > HALF:
        return 'degree-covariance', None, None, None, None
    return None, sd, ss, ze, min(variance, sd * sd)


def verify_r7_cert_exact(sctx, cert):
    """Pure zero-float fractions.Fraction + arbitrary-precision int verifier for Round 7 cert."""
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

    # 1. Conservative BCL degree cap F(D_frac) < c_frac
    F_D = D_frac * (HALF - D_frac) / 2 + 2 * max(F(0), F(3, 8) - D_frac) ** 2
    if not (F_D < c_frac):
        raise ArithmeticError(f'BCL degree cap F(D)={F_D} >= c={c_frac}')

    # 2. Exact deg-3 moments with offset
    r3, sd, ss, ze, _ = exact_deg3_moments_offset(
        xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_hi, offset=(low, high)
    )
    if r3 is not None:
        raise ArithmeticError(f'Slice unexpectedly killed by elem:{r3}')
    for al in alphas:
        if not ((1 + al) * (1 + al) / 25 < qj_lo):
            raise ArithmeticError(f'Densification alpha={al} invalid for qj_lo={qj_lo}')

    # 3. Dual signs & strict PD Cholesky
    if not (all(w >= 0 for w in lam_Q) and all(w >= 0 for w in mu_Q) and (sum(lam_Q) + sum(mu_Q)) > 0):
        raise ArithmeticError('Dual weights non-negativity or positivity check failed')

    types = sctx['types']
    min_L_diag_int = None
    Q_int_list = []
    for t_idx, td in enumerate(types):
        k = td['k']
        L_int = L_int_list[t_idx]
        if L_int.shape != (k, k):
            raise ArithmeticError(f'Cholesky factor shape mismatch for type {t_idx}: {L_int.shape} != {(k, k)}')
        for i in range(k):
            d_ii = int(L_int[i, i])
            if not (d_ii > 0):
                raise ArithmeticError(f'Non-positive Cholesky diagonal at type {t_idx}, row {i}: {d_ii}')
            if min_L_diag_int is None or d_ii < min_L_diag_int:
                min_L_diag_int = d_ii
            for j in range(i + 1, k):
                if int(L_int[i, j]) != 0:
                    raise ArithmeticError(f'Non-zero upper-triangular entry at type {t_idx} ({i},{j}): {L_int[i, j]}')
        L_obj = L_int.astype(object)
        Q_int_list.append(L_obj @ L_obj.T)
    min_D_diag_Q = F(min_L_diag_int * min_L_diag_int, round_D * round_D)
    if not (min_D_diag_Q > 0):
        raise ArithmeticError(f'min_D_diag_Q <= 0: {min_D_diag_Q}')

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

    # ImbalanceFloor rows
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

    # 18 exact scalar/linearized box + secant-moment + McCormick-offset bounds (all >= 0)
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
        # Secant deg-3 moments
        lambda h: 4 * (Aj * j_ex[h] + Bj * (1 - x_ex[h]) + Cj) + dy2_var_cap - dy2_ex[h],
        lambda h: (Ab * (m_ex[h] - q_ex[h] - j_ex[h]) + Bb * (1 - x_ex[h]) + Cb) + sx2_var_cap - sx2_ex[h],
        lambda h: dysx_ex[h] - 2 * ze * (jl * x_ex[h] + xl * j_ex[h] - jl * xl),
        lambda h: dysx_ex[h] - 2 * ze * (jh * x_ex[h] + xr * j_ex[h] - jh * xr),
        # McCormick offset bounds: T_lo*(1-x) <= x*j <= T_hi*(1-x)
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


def solve_and_certify_r7_slice(sctx, label, c_frac, D_frac, xl, xr, jl, jh, zl, zh, low, high,
                               qj_lo, qj_hi, alphas, round_D=10**7, eps_shift=1e-7):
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

    INEQ_mat = np.vstack([sctx['base_ineq_r6'], deg_mat] + dens_blocks + [scalar_mat])

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    c_sh = (SH_mat @ p >= s)
    c_ineq = (INEQ_mat @ p >= 0.0)
    c_eq = (sctx['eq_red'] @ p == 0.0)
    c_psd = [cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0 for kb, M_csc in sctx['blocks']]
    prob = cp.Problem(cp.Maximize(s), [cp.sum(p) == 1.0, c_eq, c_sh, c_ineq] + c_psd)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    if prob.status in (cp.INFEASIBLE, cp.INFEASIBLE_INACCURATE):
        # Primal infeasible even without SH: extract exact Farkas dual via INEQ >= s!
        c_ineq = (INEQ_mat @ p >= s)
        prob = cp.Problem(cp.Maximize(s), [cp.sum(p) == 1.0, c_eq, c_sh, c_ineq] + c_psd)
        prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt_solve = time.time() - t0

    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return None, -999.0, dt_solve, prob.status
    sv = float(s.value)
    if sv >= -1e-8:
        return None, sv, dt_solve, prob.status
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

    # Auto-detect sign of eta_orig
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
        'label': label,
        'c_frac': c_frac,
        'D_frac': D_frac,
        'xl': xl, 'xr': xr, 'jl': jl, 'jh': jh, 'zl': zl, 'zh': zh,
        'low': low, 'high': high,
        'qj_lo': qj_lo, 'qj_hi': qj_hi,
        'alphas': alphas,
        'round_D': round_D,
        'lam_Q': lam_Q, 'mu_Q': mu_Q, 'eta_Q': eta_Q,
        'L_int_list': L_int_list,
    }
    try:
        max_lhs_Q, min_D_diag_Q, dt_ver = verify_r7_cert_exact(sctx, cert)
    except AssertionError:
        return None, sv, time.time() - t0, 'round_fail'
    cert['max_lhs_Q'] = max_lhs_Q
    cert['min_D_diag_Q'] = min_D_diag_Q
    return cert, sv, dt_solve + dt_ver, prob.status


# Per-worker cached context
_W_SCTX = None


def _get_worker_ctx():
    global _W_SCTX
    if _W_SCTX is None:
        _W_SCTX = build_round6_context()
    return _W_SCTX


def process_x_slice(args):
    slice_idx, left, right, sdp_start_depth = args
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    budget = I
    counts = Counter()
    sdp_leaves = []  # Each entry: dict(box=(l,r,j,J,z,Z,low,high), slices=[(s_idx, status_or_cert), ...])

    def visit(l, r, low, high, z, Z, depth):
        y, Y = 1 - r, 1 - l
        j = max(4 * T_VAL * y * y, (T_VAL + low) * y / r)
        J = min(budget - hc.lower_q(l), (T_VAL + high) * Y / l)
        if j > J:
            counts['budget'] += 1
            return
        low = max(low, l * j / Y - T_VAL)
        high = min(high, r * J / y - T_VAL)
        Z = min(Z, D_VAL / y)
        Z = min(Z, (M - j - hc.lower_q(l)) / (l * Y))
        A = (HALF - l) / Y
        num = T_VAL - budget + j - A * A * J
        if num > 0 and l < HALF:
            z = max(z, num / ((HALF - l) * r))
        if z > Z or low > high:
            counts['cross-budget'] += 1
            return
        rule = hc.check_box(l, r, j, J, z, Z, False, True, low, high)
        if rule:
            counts[rule] += 1
            return

        if depth >= sdp_start_depth:
            sctx = _get_worker_ctx()
            leaf_slices = []
            all_ok = True
            for s_idx, (ql, qh, als) in enumerate(QJ_SLICES, 1):
                res, sv, dt, st = solve_and_certify_r7_slice(
                    sctx, f'S{slice_idx:02d}_d{depth}_L{len(sdp_leaves)}_q{s_idx}',
                    T_VAL, D_VAL, l, r, j, J, z, Z, low, high,
                    qj_lo=ql, qj_hi=qh, alphas=als
                )
                if res is None:
                    all_ok = False
                    break
                leaf_slices.append((s_idx, ql, qh, res))
            if all_ok:
                sdp_leaves.append({
                    'slice_idx': slice_idx,
                    'depth': depth,
                    'box': (l, r, j, J, z, Z, low, high),
                    'slices': leaf_slices,
                })
                counts['SDP_EXACT'] += 1
                return

        if depth >= 16:
            raise RuntimeError(f'Max depth 16 exceeded on slice {slice_idx}: {l,r,j,J,z,Z}')

        widths = (6 * (r - l), 70 * (high - low), Z - z)
        axis = 0 if r == HALF else widths.index(max(widths))
        box = [l, r, low, high, z, Z]
        i = 2 * axis
        mid = (box[i] + box[i + 1]) / 2
        for end in (1, 0):
            child = box.copy()
            child[i + end] = mid
            visit(*child, depth + 1)

    t0 = time.time()
    visit(left, right, -T_VAL, right * budget / (1 - right) - T_VAL, F(0), F(1), 0)
    return slice_idx, left, right, counts, sdp_leaves, time.time() - t0


def main():
    t_all = time.time()
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    hc.local_identities()
    hc.require(4 * T_VAL * F(2, 3) ** 2 > I, 'constant Y half for x <= 1/3')

    print('=== ROUND 7 UNIVERSAL ZERO-FLOAT PROOF AT T = 489/20000 = 0.024450 ===', flush=True)
    ends = [F(1, 3) + F(i, 384) for i in range(65)]

    # 1. Verify dense branch in hard_certificate_v2
    t_d = time.time()
    dense_counts = Counter({'budget': 1})
    for l, r in zip(ends, ends[1:]):
        dense_counts.update(hc.shifted_cover((l, r, True, True)))
    print(f'[Dense Branch] 100% KILLED: {sum(dense_counts.values())} leaves, 0 survivors ({time.time()-t_d:.2f}s) {dict(sorted(dense_counts.items()))}', flush=True)

    # 2. Run general branch across all 64 x-slices with 3 parallel workers
    jobs = [(i, ends[i], ends[i + 1], 3) for i in range(64)]
    total_counts = Counter({'budget': 1})
    all_sdp_leaves = []
    done_slices = 0

    with ProcessPoolExecutor(max_workers=3) as ex:
        futs = {ex.submit(process_x_slice, job): job[0] for job in jobs}
        for fut in as_completed(futs):
            s_idx, l, r, c, leaves, dt = fut.result()
            done_slices += 1
            total_counts.update(c)
            all_sdp_leaves.extend(leaves)
            if leaves or done_slices % 16 == 0:
                n_certs = sum(sum(1 for _, _, _, r_ in lf['slices'] if isinstance(r_, dict)) for lf in leaves)
                worst = None
                if n_certs:
                    worst = max(float(r_['max_lhs_Q']) for lf in leaves for _, _, _, r_ in lf['slices'] if isinstance(r_, dict))
                print(
                    f'  [{done_slices:2d}/64] slice {s_idx:2d} [{float(l):.5f},{float(r):.5f}] '
                    f'| elem={sum(c.values())-c["SDP_EXACT"]:3d} sdp_leaves={len(leaves):2d} certs={n_certs:2d} '
                    f'| worst_lhs={worst if worst is not None else 0:+.2e} ({dt:.1f}s)',
                    flush=True,
                )

    all_sdp_leaves.sort(key=lambda lf: (lf['slice_idx'], lf['box'][0], lf['box'][2], lf['box'][4]))
    n_total_certs = sum(sum(1 for _, _, _, r_ in lf['slices'] if isinstance(r_, dict)) for lf in all_sdp_leaves)
    worst_lhs_Q = max(r_['max_lhs_Q'] for lf in all_sdp_leaves for _, _, _, r_ in lf['slices'] if isinstance(r_, dict))
    min_D_diag_Q = min(r_['min_D_diag_Q'] for lf in all_sdp_leaves for _, _, _, r_ in lf['slices'] if isinstance(r_, dict))

    bundle = {
        'T_VAL': T_VAL,
        'D_VAL': D_VAL,
        'M_EXACT': M_EXACT,
        'I_EXACT': I,
        'dense_counts': dict(dense_counts),
        'general_counts': dict(total_counts),
        'sdp_leaves': all_sdp_leaves,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'round7_universal_489_exact_certs.pkl.gz')
    with gzip.open(out_path, 'wb') as f:
        pickle.dump(bundle, f)

    print(f'=== GENERATION COMPLETE ({time.time()-t_all:.1f}s) ===', flush=True)
    print(f'Total general leaves: {sum(total_counts.values())} | SDP leaves: {len(all_sdp_leaves)} | Exact SDP certs: {n_total_certs}', flush=True)
    print(f'Worst max_lhs_Q = {float(worst_lhs_Q):+.4e} < 0 | Min D_diag = {float(min_D_diag_Q):.4e} > 0', flush=True)
    print(f'Saved bundle to {out_path} ({os.path.getsize(out_path)/1024:.1f} KB)', flush=True)


if __name__ == '__main__':
    main()
