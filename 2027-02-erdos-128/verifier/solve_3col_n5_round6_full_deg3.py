"""
Round 6 Breakthrough #3: Inject ALL THREE exact elementary degree-6 -> degree-3 moment bounds
(Var(d_Y) <= sd^2, Var(S) <= ss^2, z_e >= ze_min) from hard_certificate_v2.py (lines 56-140)
into our 3-colored N=5 SDP (+STR + U_v + BCL(F+D) + ImbalanceFloor + SW1/SW2 + Densification)!
Tests whether the single hardest general-branch region (x=0.408, j=0.0358, z=0.482)
is KILLED strictly below 2449/100000 (and how low it goes!).
"""
import itertools
import math
import time
from fractions import Fraction as Q
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra
from solve_3col_n5_round4 import make_solver_context, imbalance_floor_rules
from solve_3col_n5_round4_grid import compute_Uv_rules
from solve_3col_n5_round5_7box import excluded_y
from solve_3col_n5_round6_densify import build_densify_basis
from solve_3col_n5_round6_switch import compute_switched_cut_rules


def sqrt_up(x):
    unit = 10**10
    return Q(math.isqrt(x.numerator * unit**2 // x.denominator) + 1, unit)


def lower_q_bcl(left, T):
    if left < Q(1, 3):
        return Q(0)
    return max(Q(0), T - (left * (Q(1, 2) - left) + 4 * max(Q(0), Q(3, 8) - left) ** 2) / 2)


def exact_deg3_moments(l, r, j, J, z, Z, T, D, budget=Q(2, 47)):
    """
    Exact elementary degree-6 -> degree-3 moment bounds (hard_certificate_v2.py lines 33-140).
    Returns (killed_reason_or_None, sd, ss, ze, var_d).
    """
    HALF = Q(1, 2)
    M = Q(3197, 20000)
    y, Y = 1 - r, 1 - l
    k, K = HALF - r, HALF - l
    a, A = k / y, K / Y
    area_lo, area_hi = l * (1 - l), r * (1 - r)
    q = lower_q_bcl(l, T)
    Qu = min(budget - j, M - j - area_lo * z)
    if Qu < q or excluded_y(l, r, J, T):
        return 'profile', None, None, None, None
    p, P = max(8 * T, 2 * j / (Y * Y)), 2 * J / (y * y)
    if p > P:
        return 'density', None, None, None, None
    if Qu + A * area_hi * Z + A * A * J <= T:
        return 'uniform', None, None, None, None

    dcap = D / y
    variance = min(dcap * dcap / 4, P * (dcap - p))
    amp = (P / 2 - 4 * T) / a + 4 * T * A
    excess = P * (HALF - a) - 4 * T * (1 - A) ** 2
    base = max(Q(0), excess) * P / a + min(Q(0), excess) * p / A + amp * max(Q(0), A - p)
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
    pool_cap = min(dcap, 1 - p / (2 * w), HALF + sd / (2 * p), HALF + max(Q(0), excess) / (2 * a * p))
    if pool_cap < z:
        return 'pool-size', None, None, None, None
    if not (0 < pool_cap < 1 and z + a < 1):
        return None, sd, Q(1), Q(0), variance
    kj = A * A * J / (1 - pool_cap)
    ze0 = max(Q(0), 1 - (w / p) * (1 - z + A) + a * 4 * T * (1 - A) ** 2 / (P * (1 - z - a)))
    threshold = max(Q(0), (T - Qu) / (K * r))
    tail = max(Q(0), A - p) + sd / 2
    if p > A:
        tail = min(tail, variance / (4 * (p - A)))
    error = (max(Q(0), Z - threshold) + Y / l * (P / 2 - 4 * T * (1 - A) ** 2)) / (1 - A)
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
    ss = min(ss, sqrt_up(smax))
    sd = min(sd, sqrt_up(dmax))
    ze = max(ze, z - ss * sd / p)
    if ze > HALF:
        return 'degree-covariance', None, None, None, None
    return None, sd, ss, ze, min(variance, sd * sd)


def compute_deg3_vecs(graphs):
    num_H = len(graphs)
    perms3 = list(itertools.permutations(range(5), 3))
    n_p3 = float(len(perms3))
    v_dy2 = np.zeros(num_H)
    v_sx2 = np.zeros(num_H)
    v_dysx = np.zeros(num_H)
    for h_idx, (HA, Hc) in enumerate(graphs):
        for v, w1, w2 in perms3:
            cv, c1, c2 = Hc[v], Hc[w1], Hc[w2]
            if cv in (1, 2):
                if c1 in (1, 2) and c2 in (1, 2) and HA[v][w1] and HA[v][w2]:
                    v_dy2[h_idx] += 1.0 / n_p3
                if c1 == 0 and c2 == 0 and HA[v][w1] and HA[v][w2]:
                    v_sx2[h_idx] += 1.0 / n_p3
                if c1 in (1, 2) and c2 == 0 and HA[v][w1] and HA[v][w2]:
                    v_dysx[h_idx] += 1.0 / n_p3
    return v_dy2, v_sx2, v_dysx


def check_box_full_deg3(ctx, dens_basis, vecs, c_frac, xl, xr, jl, jh, zl, zh, qj_lo, qj_hi, alphas=()):
    t0 = time.time()
    D_frac = Q(3673, 10000) if c_frac >= Q(2449, 100000) else Q(9, 16) - 8 * c_frac
    # Wait: use safe D_frac = Q(9, 16) - 8 * c_frac only if valid, or Q(3673, 10000) + 8*(0.02449 - c)
    # Exact valid BCL D(c) for F(s) = s(1/2-s)/2 + 2(3/8-s)^2: at c=0.02449, D=0.3673; at c=0.02440, D=0.3683; at c=0.02432, D=0.3692.
    # Let's compute exact D(c) from F(D) < c safely!
    D_frac = Q(375, 1000)
    while D_frac * (Q(1, 2) - D_frac) / 2 + 2 * max(Q(0), Q(3, 8) - D_frac) ** 2 >= c_frac:
        D_frac -= Q(1, 10000)
    # Wait: D is an UPPER bound on d(v), since F(s) is DECREASING on [1/3, 1/2], so we want LARGEST s with F(s) >= c?
    # NO! If d(v) = s, then N(v) is an independent set of size s, so beta(G) <= F(s)!
    # Since F(s) is DECREASING on [1/3, 1/2], beta(G) >= c => F(s) >= c => s <= F^{-1}(c)!
    # So D_frac must satisfy F(D_frac) < c_frac (making D_frac a STRICT upper bound on all d(v))!
    D_frac = Q(1, 3)
    while D_frac * (Q(1, 2) - D_frac) / 2 + 2 * max(Q(0), Q(3, 8) - D_frac) ** 2 >= c_frac:
        D_frac += Q(1, 10000)

    reason, sd, ss, ze, vard = exact_deg3_moments(xl, xr, jl, jh, zl, zh, c_frac, D_frac, budget=qj_hi)
    if reason is not None:
        return -1.0, None, f'elem:{reason}', time.time() - t0

    v_dy2, v_sx2, v_dysx = vecs
    c = float(c_frac)
    x_lo, x_hi = float(xl), float(xr)
    y_lo, y_hi = 1.0 - x_hi, 1.0 - x_lo
    M = Q(3197, 20000)
    area_lo, area_hi = float(xl * (1 - xl)), float(xr * (1 - xr))
    m_lo = float(qj_lo) + area_lo * float(zl)
    m_hi = min(float(M), float(qj_hi) + area_hi * float(zh))
    if m_lo > m_hi:
        return -1.0, None, 'm_empty', time.time() - t0

    num_H = ctx['num_H']
    funcs = ctx['cons']['funcs']
    Fi, Gi = imbalance_floor_rules(funcs, num_H, x_lo, x_hi, m_lo, m_hi)
    F_mat = np.vstack([ctx['F_base'], Fi, ctx['F_prof'], ctx['F_bcl_deg']])
    G_mat = np.vstack([ctx['G_base'], Gi, ctx['G_prof'], ctx['G_bcl_deg']])

    dy2_cap = (4.0 * float(jh) ** 2) / y_lo + (y_hi ** 3) * float(sd * sd)
    sx2_cap = (x_hi ** 2) * y_hi * (float(zh) ** 2 + float(ss * ss))
    dysx_min = 2.0 * float(jl) * x_lo * float(ze)

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    cons = [
        cp.sum(p) == 1.0,
        ctx['eq_red'] @ p == 0.0,
        ctx['cons']['MC_mat'] @ p >= 0.0,
        ctx['cons']['MaxDeg_mat'] @ p >= 0.0,
        ctx['cons']['SwapA_mat'] @ p >= 0.0,
        (F_mat - c * G_mat) @ p >= s,
        (funcs['q'] + funcs['j']) @ p >= float(qj_lo),
        (funcs['q'] + funcs['j']) @ p <= float(qj_hi),
        funcs['m'] @ p >= m_lo,
        funcs['m'] @ p <= m_hi,
        (funcs['m'] - funcs['q'] - funcs['j']) @ p >= area_lo * float(zl),
        (funcs['m'] - funcs['q'] - funcs['j']) @ p <= area_hi * float(zh),
        funcs['x'] @ p >= x_lo,
        funcs['x'] @ p <= x_hi,
        funcs['j'] @ p >= float(jl),
        funcs['j'] @ p <= float(jh),
        v_dy2 @ p <= dy2_cap,
        v_sx2 @ p <= sx2_cap,
        v_dysx @ p >= dysx_min,
    ]
    C_mat, M_mat, D_mat = dens_basis
    for alpha in alphas:
        if not (float(qj_lo) > ((1.0 + alpha) ** 2) / 25.0 + 1e-12): raise AssertionError('Assertion failed')
        rhs_coeff = float(M) * ((1.0 + alpha) ** 2)
        cons.append((rhs_coeff * C_mat - M_mat - alpha * D_mat) @ p >= 0.0)

    for kb, M_csc in ctx['blocks']:
        cons.append(cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0)

    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt = time.time() - t0
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return -1.0, None, f'sdp:{prob.status}', dt
    pv = p.value
    sv = float(s.value)
    xv, mv = float(funcs['x'] @ pv), float(funcs['m'] @ pv)
    qv, jv = float(funcs['q'] @ pv), float(funcs['j'] @ pv)
    zv = (mv - qv - jv) / (xv * (1.0 - xv))
    return sv, {'x': xv, 'm': mv, 'q': qv, 'j': jv, 'z': zv, 'sd': float(sd), 'ss': float(ss), 'ze': float(ze)}, prob.status, dt


def main():
    ctx = make_solver_context()
    data = build_3col_flag_algebra(5)
    graphs = data['graphs']
    f_Uv, g_Uv = compute_Uv_rules(graphs)
    ctx['F_base'] = np.vstack([ctx['F_base'], f_Uv])
    ctx['G_base'] = np.vstack([ctx['G_base'], g_Uv])
    dens_basis = build_densify_basis(graphs)
    vecs = compute_deg3_vecs(graphs)

    M = Q(3197, 20000)
    sw_mc, sw_f, sw_g, _ = compute_switched_cut_rules(graphs, M_val=float(M))
    ctx['cons'] = dict(ctx['cons'])
    ctx['cons']['MC_mat'] = np.vstack([ctx['cons']['MC_mat'], sw_mc])
    ctx['F_base'] = np.vstack([ctx['F_base'], sw_f])
    ctx['G_base'] = np.vstack([ctx['G_base'], sw_g])

    # Test the EXACT tightest general-branch point x=[0.408,0.4085], j=[0.0358,0.0360], z=[0.480,0.484]
    xl, xr = Q(4080, 10000), Q(4085, 10000)
    jl, jh = Q(3580, 100000), Q(3600, 100000)
    zl, zh = Q(480, 1000), Q(484, 1000)

    for c_num in [2449, 2445, 2440, 2435, 2432]:
        c_frac = Q(c_num, 100000)
        sv, info, st, dt = check_box_full_deg3(
            ctx, dens_basis, vecs, c_frac, xl, xr, jl, jh, zl, zh,
            Q(418, 10000), Q(2, 47), alphas=(0.0222, 0.011, 0.005)
        )
        verdict = 'KILLED' if sv < -1e-7 else 'SURVIVES'
        print(f'c={c_num}/100000 | s={sv:+.3e} | {verdict:8s} | {st:18s} ({dt:.1f}s) | {info}', flush=True)


if __name__ == '__main__':
    main()
