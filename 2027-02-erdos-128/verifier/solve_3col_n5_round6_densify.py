"""
Round 6 Unlock Test: Exact Degree-5 Densification Rule on the General Branch!
For any slice with q + j >= floor > (1 + alpha)^2 / 25, cloning any vertex v by weight alpha
cannot push edge density m' = (m + alpha * d(v)) / (1 + alpha)^2 >= M = 3197/20000
(otherwise BCL Dense gives q + j <= (1 + alpha)^2 / 25 < floor).
Hence for EVERY vertex v:
    M * (1 + alpha)^2 - m - alpha * d(v) >= 0.
Multiplying by all 1-rooted 3-vertex flags F_3^(1)(v) gives exact degree-5 linear inequalities
on our 3-colored N=5 flag algebra!
"""
import itertools
import time
from fractions import Fraction as Q
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra, canon_3col_flag
from solve_3col_n4 import deduplicate_rows
from solve_3col_n5_round4 import make_solver_context, imbalance_floor_rules
from solve_3col_n5_round4_grid import compute_Uv_rules
from solve_3col_n5_round5_7box import excluded_y


def build_densify_basis(graphs):
    """
    Precompute for every 1-rooted 3-vertex flag F_3^(1)(v):
      - C_mat: coefficient of 1 * F_3(v)
      - M_mat: coefficient of m * F_3(v)   (where m = 0.5 * A[p3, p4])
      - D_mat: coefficient of d(v) * F_3(v) (where d(v) = A[p0, p3])
    So for any alpha > 0, the exact degree-5 densification matrix is:
      (M * (1 + alpha)^2) * C_mat - M_mat - alpha * D_mat >= 0.
    """
    t0 = time.time()
    num_H = len(graphs)
    perms5 = list(itertools.permutations(range(5)))
    n_perms = float(len(perms5))

    f3_1r_ids = {0: {}, 1: {}, 2: {}}
    for HA, Hc in graphs:
        for r in range(5):
            others = [u for u in range(5) if u != r]
            for sub2 in itertools.combinations(others, 2):
                verts = (r,) + sub2
                subA = tuple(tuple(HA[u][v] for v in verts) for u in verts)
                subc = tuple(Hc[u] for u in verts)
                key = canon_3col_flag(subA, subc, 1)
                d = f3_1r_ids[Hc[r]]
                if key not in d:
                    d[key] = len(d)
    nF3 = {c: len(f3_1r_ids[c]) for c in (0, 1, 2)}

    C_rows = [np.zeros((nF3[c], num_H)) for c in (0, 1, 2)]
    M_rows = [np.zeros((nF3[c], num_H)) for c in (0, 1, 2)]
    D_rows = [np.zeros((nF3[c], num_H)) for c in (0, 1, 2)]

    for h_idx, (HA, Hc) in enumerate(graphs):
        cache = {}
        for p0 in range(5):
            others = [u for u in range(5) if u != p0]
            for sub2 in itertools.combinations(others, 2):
                verts = (p0,) + sub2
                subA = tuple(tuple(HA[u][v] for v in verts) for u in verts)
                subc = tuple(Hc[u] for u in verts)
                cache[(p0, sub2)] = f3_1r_ids[Hc[p0]][canon_3col_flag(subA, subc, 1)]

        for p0, p1, p2, p3, p4 in perms5:
            vc = Hc[p0]
            c12 = (p1, p2) if p1 < p2 else (p2, p1)
            fi = cache[(p0, c12)]
            C_rows[vc][fi, h_idx] += 1.0 / n_perms
            if HA[p3][p4]:
                M_rows[vc][fi, h_idx] += 0.5 / n_perms
            if HA[p0][p3]:
                D_rows[vc][fi, h_idx] += 1.0 / n_perms

    C_mat = np.vstack(C_rows)
    M_mat = np.vstack(M_rows)
    D_mat = np.vstack(D_rows)
    # Deduplicate (C, M, D) triples
    CMD = deduplicate_rows(np.hstack([C_mat, M_mat, D_mat]))
    C_mat = CMD[:, :num_H]
    M_mat = CMD[:, num_H:2*num_H]
    D_mat = CMD[:, 2*num_H:]
    print(f'Built exact degree-5 densification basis: {C_mat.shape[0]} rows in {time.time()-t0:.2f}s', flush=True)
    return C_mat, M_mat, D_mat


def check_general_slice(ctx, dens_basis, c_frac, x_lo_frac, x_hi_frac, m_lo_frac, m_hi_frac,
                        qj_lo_frac, qj_hi_frac, alphas=()):
    t0 = time.time()
    c = float(c_frac)
    x_lo, x_hi = float(x_lo_frac), float(x_hi_frac)
    m_lo, m_hi = float(m_lo_frac), float(m_hi_frac)
    M_val = 3197.0 / 20000.0
    num_H = ctx['num_H']
    funcs = ctx['cons']['funcs']

    # excluded_y j_min
    denom = 10**6
    lo, hi = 0, int(qj_hi_frac * denom)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if excluded_y(x_lo_frac, x_hi_frac, Q(mid, denom), c_frac):
            lo = mid
        else:
            hi = mid - 1
    j_min_frac = Q(lo, denom)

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
        (funcs['q'] + funcs['j']) @ p >= float(qj_lo_frac),
        (funcs['q'] + funcs['j']) @ p <= float(qj_hi_frac),
        funcs['m'] @ p >= m_lo,
        funcs['m'] @ p <= m_hi,
        funcs['x'] @ p >= x_lo,
        funcs['x'] @ p <= x_hi,
        funcs['j'] @ p >= float(j_min_frac),
    ]
    C_mat, M_mat, D_mat = dens_basis
    for alpha in alphas:
        if not (float(qj_lo_frac) > ((1.0 + alpha) ** 2) / 25.0 + 1e-12): raise AssertionError('Assertion failed')
        rhs_coeff = M_val * ((1.0 + alpha) ** 2)
        cons.append((rhs_coeff * C_mat - M_mat - alpha * D_mat) @ p >= 0.0)

    for kb, M_csc in ctx['blocks']:
        cons.append(cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0)

    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt = time.time() - t0
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return -1.0, None, dt, prob.status
    pv = p.value
    sv = float(s.value)
    xv, mv = float(funcs['x'] @ pv), float(funcs['m'] @ pv)
    qv, jv = float(funcs['q'] @ pv), float(funcs['j'] @ pv)
    zv = (mv - qv - jv) / (xv * (1.0 - xv))
    return sv, {'x': xv, 'm': mv, 'q': qv, 'j': jv, 'qj': qv + jv, 'z': zv}, dt, prob.status


def main():
    ctx = make_solver_context()
    data = build_3col_flag_algebra(5)
    f_Uv, g_Uv = compute_Uv_rules(data['graphs'])
    ctx['F_base'] = np.vstack([ctx['F_base'], f_Uv])
    ctx['G_base'] = np.vstack([ctx['G_base'], g_Uv])
    dens_basis = build_densify_basis(data['graphs'])

    M = Q(3197, 20000)
    c_frac = Q(2449, 100000)
    xl, xr = Q(405, 1000), Q(406, 1000)

    print(f'=== DENSIFICATION ABLATION AT x=[0.405, 0.406], c = 2449/100000 ===', flush=True)
    # 1. Test m <= 0.148 with narrow x=[0.405, 0.406] first!
    for ml, mh in [(Q(130, 1000), Q(148, 1000)), (Q(148, 1000), Q(156, 1000)), (Q(156, 1000), M)]:
        sv, info, dt, st = check_general_slice(ctx, dens_basis, c_frac, xl, xr, ml, mh, Q(0), Q(2, 47), alphas=())
        print(f'  NO-DENS m=[{float(ml):.3f},{float(mh):.5f}] q+j<=2/47 | s={sv:+.3e} ({dt:.1f}s) | {info}', flush=True)

    # 2. Test q+j slices on m in [0.148, M] WITH exact degree-5 densification!
    slices = [
        (Q(0), Q(1, 25), ()),
        (Q(1, 25), Q(404, 10000), ()),
        (Q(404, 10000), Q(410, 10000), (0.0049,)),
        (Q(410, 10000), Q(418, 10000), (0.0124, 0.006)),
        (Q(418, 10000), Q(2, 47), (0.0222, 0.011, 0.005)),
    ]
    print('\n--- q+j slices on m in [0.148, M] WITH exact degree-5 densification ---', flush=True)
    for ql, qh, als in slices:
        sv, info, dt, st = check_general_slice(ctx, dens_basis, c_frac, xl, xr, Q(148, 1000), M, ql, qh, alphas=als)
        verdict = 'KILLED' if sv < -1e-7 else 'SURVIVES'
        print(f'  q+j=[{float(ql):.5f},{float(qh):.5f}] alphas={als} | s={sv:+.3e} | {verdict:8s} ({dt:.1f}s) | {info}', flush=True)


if __name__ == '__main__':
    main()
