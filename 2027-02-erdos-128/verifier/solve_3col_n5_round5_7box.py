"""
Round 5 Kill Shot: 7-way sub-box split of [0.370, 0.405] x [M, 0.180]
(width 0.005 in x) + exact degree-6 Y-profile quadratic (excluded_y => j >= j_min).
"""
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


def quadratic_min(A, B, C, lo, hi):
    v = max(lo, min(hi, -B / (2 * A)))
    return (A * v + B) * v + C


def excluded_y(l, r, j, T):
    HALF = Q(1, 2)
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
        quadratic_min(1 + 4 * T, 2 * (diff - p0), const - diff, Q(0), 1 - cl) >= 0
        and quadratic_min(1, 4 * T * a - diff * (1 / a - 2) - 2 * p0, const, a, Q(1)) >= 0
    )


def find_j_min_2prof(l_frac, r_frac, c_frac, denom=10**6):
    lo, hi = 0, int(Q(1, 25) * denom)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if excluded_y(l_frac, r_frac, Q(mid, denom), c_frac):
            lo = mid
        else:
            hi = mid - 1
    j_frac = Q(lo, denom)
    if lo > 0:
        if not (excluded_y(l_frac, r_frac, j_frac, c_frac)): raise AssertionError('Assertion failed')
    return j_frac


def check_subbox_c(ctx, c_frac, x_lo_frac, x_hi_frac, m_lo_frac, m_hi_frac):
    t0 = time.time()
    c = float(c_frac)
    x_lo, x_hi = float(x_lo_frac), float(x_hi_frac)
    m_lo, m_hi = float(m_lo_frac), float(m_hi_frac)
    num_H = ctx['num_H']
    funcs = ctx['cons']['funcs']
    j_min_frac = find_j_min_2prof(x_lo_frac, x_hi_frac, c_frac)

    Fi, Gi = imbalance_floor_rules(funcs, num_H, x_lo, x_hi, m_lo, m_hi)
    F_mat = np.vstack([ctx['F_base'], Fi, ctx['F_prof'], ctx['F_bcl_deg']])
    G_mat = np.vstack([ctx['G_base'], Gi, ctx['G_prof'], ctx['G_bcl_deg']])

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    cons = [
        cp.sum(p) == 1.0,
        ctx['eq_red'] @ p == 0.0,
        ctx['cons']['MC_mat'] @ p >= 0.0,
        ctx['cons']['MaxDeg_mat'] @ p >= 0.0,
        ctx['cons']['SwapA_mat'] @ p >= 0.0,
        (F_mat - c * G_mat) @ p >= s,
        (funcs['q'] + funcs['j']) @ p <= 1.0 / 25.0,
        funcs['m'] @ p >= m_lo,
        funcs['m'] @ p <= m_hi,
        funcs['x'] @ p >= x_lo,
        funcs['x'] @ p <= x_hi,
        funcs['j'] @ p >= float(j_min_frac),
    ]
    for kb, M_csc in ctx['blocks']:
        cons.append(cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0)

    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt = time.time() - t0
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return -1.0, None, j_min_frac, dt, prob.status
    pv = p.value
    sv = float(s.value)
    info = {
        'm': float(funcs['m'] @ pv),
        'x': float(funcs['x'] @ pv),
        'q': float(funcs['q'] @ pv),
        'j': float(funcs['j'] @ pv),
    }
    return sv, info, j_min_frac, dt, prob.status


def main():
    ctx = make_solver_context()
    data = build_3col_flag_algebra(5)
    f_Uv, g_Uv = compute_Uv_rules(data['graphs'])
    ctx['F_base'] = np.vstack([ctx['F_base'], f_Uv])
    ctx['G_base'] = np.vstack([ctx['G_base'], g_Uv])

    M = Q(3197, 20000)
    M_HI = Q(9, 50)
    edges = [Q(370, 1000), Q(375, 1000), Q(380, 1000), Q(385, 1000),
             Q(390, 1000), Q(395, 1000), Q(400, 1000), Q(405, 1000)]
    subboxes = list(zip(edges[:-1], edges[1:]))

    for c_num in [2448, 2430, 2420, 2410, 2400]:
        c_frac = Q(c_num, 100000)
        print(f'\n=== Testing ALL 7 sub-boxes at c = {c_num}/100000 = {float(c_frac):.5f} ===', flush=True)
        all_killed = True
        for xl, xr in subboxes:
            sv, info, jmin, dt, st = check_subbox_c(ctx, c_frac, xl, xr, M, M_HI)
            killed = (sv < -1e-7)
            if not killed:
                all_killed = False
            verdict = 'KILLED' if killed else 'SURVIVES'
            inf_str = f"x={info['x']:.4f} m={info['m']:.4f} q={info['q']:.4f} j={info['j']:.4f}" if info else 'infeasible'
            print(f'  x=[{float(xl):.3f},{float(xr):.3f}] j_min={float(jmin):.6f} | s={sv:+.3e} | {verdict:8s} | {st:10s} ({dt:.1f}s) | {inf_str}', flush=True)
        print(f'  >>> ALL 7 SUB-BOXES KILLED AT {c_num}/100000: {all_killed} <<<', flush=True)
        if not all_killed:
            break


if __name__ == '__main__':
    main()
