"""
Round 4: (x, m)-Binned 3-Colored N=5 Flag-Algebra SDP for Erdos #128.
Tests:
  - Track 4A: Pure (x, m)-binning + nonlinear switched-cut imbalance floor
              q + j >= 2c + (8c - 2m)h + 8c h^2  (McCormick + tangent linearization)
  - Track 4B: Full BCL inputs (q+j budget + BCL independent-set profile q >= c - F(x)
              + BCL degree cap d(v) <= 9/16 - 8c) + (x, m)-binning + imbalance floor.
"""
import itertools
import pickle
import time
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra, blowup_density_vector, canon_3col_flag
from solve_3col_n4 import build_psd_blocks, deduplicate_rows
from solve_3col_n5 import compute_3col_n5_constraints
from solve_3col_n5_v2 import compute_STR_rules


def compute_bcl_maxdeg_rules(graphs):
    """
    Exact degree-5 BCL max-degree cap:
      (9/16 - 8c - d(v)) * F4_1r(v) >= 0
    Written as f - c * g >= 0 where:
      f = (9/16 - d(v)) * F4_1r(v)
      g = 8 * F4_1r(v)
    Valid for all c <= 11/384 = 0.0286458 because every neighborhood N(v) is an
    independent set and beta(G) <= F(s) <= 9/128 - s/8 on [1/3, 1/2].
    """
    t0 = time.time()
    num_H = len(graphs)
    perms5 = list(itertools.permutations(range(5)))
    n_perms = float(len(perms5))

    # Enumerate 1-rooted 4-vertex flags by root color
    f4_1r_ids = {0: {}, 1: {}, 2: {}}
    for HA, Hc in graphs:
        for r in range(5):
            others = [u for u in range(5) if u != r]
            for sub3 in itertools.combinations(others, 3):
                verts = (r,) + sub3
                subA = tuple(tuple(HA[u][v] for v in verts) for u in verts)
                subc = tuple(Hc[u] for u in verts)
                key = canon_3col_flag(subA, subc, 1)
                d = f4_1r_ids[Hc[r]]
                if key not in d:
                    d[key] = len(d)
    nF4 = {c: len(f4_1r_ids[c]) for c in (0, 1, 2)}

    f_rows = [np.zeros((nF4[c], num_H)) for c in (0, 1, 2)]
    g_rows = [np.zeros((nF4[c], num_H)) for c in (0, 1, 2)]

    for h_idx, (HA, Hc) in enumerate(graphs):
        # Cache 1-rooted 4-flag id for (p0, sorted(p2,p3,p4))
        cache = {}
        for p0 in range(5):
            others = [u for u in range(5) if u != p0]
            for sub3 in itertools.combinations(others, 3):
                verts = (p0,) + sub3
                subA = tuple(tuple(HA[u][v] for v in verts) for u in verts)
                subc = tuple(Hc[u] for u in verts)
                cache[(p0, sub3)] = f4_1r_ids[Hc[p0]][canon_3col_flag(subA, subc, 1)]

        for p0, p1, p2, p3, p4 in perms5:
            vc = Hc[p0]
            c234 = tuple(sorted((p2, p3, p4)))
            fi = cache[(p0, c234)]
            f_rows[vc][fi, h_idx] += (9.0 / 16.0 - float(HA[p0][p1])) / n_perms
            g_rows[vc][fi, h_idx] += 8.0 / n_perms

    F_deg = np.vstack(f_rows)
    G_deg = np.vstack(g_rows)
    # Deduplicate (F, G) pairs
    FG = np.hstack([F_deg, G_deg])
    FG_dedup = deduplicate_rows(FG)
    F_deg = FG_dedup[:, :num_H]
    G_deg = FG_dedup[:, num_H:]
    print(f'Computed BCL MaxDeg rules: {F_deg.shape[0]} rows in {time.time()-t0:.2f}s', flush=True)
    return F_deg, G_deg


def bcl_profile_tangents(funcs, num_H, xs=(0.375, 0.39, 0.40, 0.415, 0.43, 0.45, 0.475)):
    """
    BCL independent-set profile: for all x in [1/3, 1/2],
      F(x) = 1/2 * (x*(1/2 - x) + max(0, 3/8 - x)^2)
    is globally C^1 and concave on [1/3, 1/2]!
      - For x in [1/3, 3/8]: F(x) = 9/128 - x/8
      - For x in [3/8, 1/2]: F(x) = x/4 - x^2/2
    So for ANY x0 in [3/8, 1/2], F(x) <= x0^2/2 + (1/4 - x0)*x for ALL x in [1/3, 1/2]!
    (At x0 = 3/8, x0^2/2 = 9/128, 1/4 - x0 = -1/8, matching [1/3, 3/8] identically!)
    Therefore q >= c - F(x) gives the globally valid linear rule:
      (q + (1/4 - x0)*x + x0^2/2 * 1) - c * 1 >= 0.
    """
    ones = np.ones(num_H)
    f_list, g_list = [], []
    for x0 in xs:
        f_vec = funcs['q'] + (0.25 - x0) * funcs['x'] + (0.5 * x0 * x0) * ones
        g_vec = ones.copy()
        f_list.append(f_vec)
        g_list.append(g_vec)
    return np.vstack(f_list), np.vstack(g_list)


def imbalance_floor_rules(funcs, num_H, x_lo, x_hi, m_lo, m_hi):
    """
    Exact valid linearized switched-cut imbalance floor on [x_lo, x_hi] x [m_lo, m_hi]:
      q + j >= 2c + (8c - 2m) h + 8c h^2,  where h = 1/2 - x in [h_lo, h_hi].
    Since mh <= m_hi*h + h_lo*m - m_hi*h_lo  AND  mh <= m_lo*h + h_hi*m - m_lo*h_hi,
    and h^2 >= 2*h0*h - h0^2 for any h0 in [h_lo, h_hi],
    we get valid linear rules f - c * g >= 0:
      f = q + j + 2 * (upper_bound_on_mh)
      g = (2 - 8*h0^2) * 1 + (8 + 16*h0) * h.
    """
    ones = np.ones(num_H)
    h_vec = 0.5 * ones - funcs['x']
    h_lo = 0.5 - x_hi
    h_hi = 0.5 - x_lo
    h_mid = 0.5 * (h_lo + h_hi)

    mh_ubs = [
        m_hi * h_vec + h_lo * funcs['m'] - (m_hi * h_lo) * ones,
        m_lo * h_vec + h_hi * funcs['m'] - (m_lo * h_hi) * ones,
    ]
    f_list, g_list = [], []
    for h0 in (h_lo, h_mid, h_hi):
        g_vec = (2.0 - 8.0 * h0 * h0) * ones + (8.0 + 16.0 * h0) * h_vec
        for mh_ub in mh_ubs:
            f_vec = funcs['q'] + funcs['j'] + 2.0 * mh_ub
            f_list.append(f_vec)
            g_list.append(g_vec)
    return np.vstack(f_list), np.vstack(g_list)


def make_solver_context():
    data = build_3col_flag_algebra(5)
    cons = compute_3col_n5_constraints(data['graphs'])
    opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv = compute_STR_rules(data['graphs'])
    F_bcl_deg, G_bcl_deg = compute_bcl_maxdeg_rules(data['graphs'])

    cons_v2 = dict(cons)
    cons_v2['SwapA_mat'] = np.vstack([cons['SwapA_mat'], opt_Sv])
    sh = list(cons['sh_rules'])
    for c in (0, 1, 2):
        sh.append((f'Sv_c{c}', f_Sv[c], g_Sv[c]))
        sh.append((f'Tv_c{c}', f_Tv[c], g_Tv[c]))
        sh.append((f'Rv_c{c}', f_Rv[c], g_Rv[c]))
    cons_v2['sh_rules'] = sh

    # C5 sanity check on ALL new rules!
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
    num_H = len(data['graphs'])
    funcs = cons_v2['funcs']

    F_prof, G_prof = bcl_profile_tangents(funcs, num_H)
    F_imb, G_imb = imbalance_floor_rules(funcs, num_H, 0.35, 0.45, 0.16, 0.25)

    for name, Fm, Gm in [
        ('BCL_MaxDeg@0.02', F_bcl_deg, G_bcl_deg),
        ('BCL_Profile@0.02', F_prof, G_prof),
        ('ImbalanceFloor@0.02', F_imb, G_imb),
    ]:
        mv = float(np.min((Fm - 0.02 * Gm) @ p_c5))
        print(f'  C5 sanity min({name}) = {mv:.3e}', flush=True)
        if not (mv > -1e-12): raise AssertionError(f'{name} failed C5 check: {mv}')
    print('  ALL ROUND 4 NEW RULES PASSED C5 SANITY CHECK!', flush=True)

    blocks = build_psd_blocks(data)
    U, svals, Vt = np.linalg.svd(cons_v2['eq_half'], full_matrices=False)
    rank = int(np.sum(svals > 1e-10))
    eq_red = Vt[:rank]

    F_base = np.vstack([f for _, f, _ in cons_v2['sh_rules']])
    G_base = np.vstack([g for _, _, g in cons_v2['sh_rules']])

    return {
        'num_H': num_H,
        'blocks': blocks,
        'cons': cons_v2,
        'eq_red': eq_red,
        'F_base': F_base,
        'G_base': G_base,
        'F_bcl_deg': F_bcl_deg,
        'G_bcl_deg': G_bcl_deg,
        'F_prof': F_prof,
        'G_prof': G_prof,
    }


def check_box_c(ctx, c, bcl_budget=1.0/25.0, x_lo=None, x_hi=None, m_lo=None, m_hi=None,
                use_imbalance=True, use_bcl_profile=False, use_bcl_deg=False):
    t0 = time.time()
    num_H = ctx['num_H']
    funcs = ctx['cons']['funcs']
    F_list = [ctx['F_base']]
    G_list = [ctx['G_base']]

    if use_imbalance and x_lo is not None and x_hi is not None and m_lo is not None and m_hi is not None:
        Fi, Gi = imbalance_floor_rules(funcs, num_H, x_lo, x_hi, m_lo, m_hi)
        F_list.append(Fi)
        G_list.append(Gi)
    if use_bcl_profile:
        # Valid whenever x >= 1/3 (enforced below when use_bcl_profile=True)
        F_list.append(ctx['F_prof'])
        G_list.append(ctx['G_prof'])
    if use_bcl_deg:
        F_list.append(ctx['F_bcl_deg'])
        G_list.append(ctx['G_bcl_deg'])

    F_mat = np.vstack(F_list)
    G_mat = np.vstack(G_list)

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    cons = [
        cp.sum(p) == 1.0,
        ctx['eq_red'] @ p == 0.0,
        ctx['cons']['MC_mat'] @ p >= 0.0,
        ctx['cons']['MaxDeg_mat'] @ p >= 0.0,
        ctx['cons']['SwapA_mat'] @ p >= 0.0,
        (F_mat - c * G_mat) @ p >= s,
    ]
    if bcl_budget is not None:
        cons.append((funcs['q'] + funcs['j']) @ p <= bcl_budget)
    if m_lo is not None:
        cons.append(funcs['m'] @ p >= m_lo)
    if m_hi is not None:
        cons.append(funcs['m'] @ p <= m_hi)
    if x_lo is not None:
        cons.append(funcs['x'] @ p >= x_lo)
    elif use_bcl_profile:
        cons.append(funcs['x'] @ p >= 1.0 / 3.0)
    if x_hi is not None:
        cons.append(funcs['x'] @ p <= x_hi)

    for kb, M_csc in ctx['blocks']:
        cons.append(cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0)

    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
    dt = time.time() - t0
    if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        return -1.0, None, dt, prob.status
    pv = p.value
    sv = float(s.value)
    info = {
        'm': float(funcs['m'] @ pv),
        'x': float(funcs['x'] @ pv),
        'y1': float(funcs['y1'] @ pv),
        'q': float(funcs['q'] @ pv),
        'j': float(funcs['j'] @ pv),
        'qj': float((funcs['q'] + funcs['j']) @ pv),
        'eS': float(funcs['eS'] @ pv),
    }
    return sv, info, dt, prob.status


def bisect_box(ctx, label, lo=0.020, hi=0.026, steps=9, **kwargs):
    t_all = time.time()
    best_info = None
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        sv, info, dt, st = check_box_c(ctx, mid, **kwargs)
        if sv >= -1e-7:
            lo = mid
            best_info = info
        else:
            hi = mid
    inf_str = ''
    if best_info:
        inf_str = f"m={best_info['m']:.4f}, x={best_info['x']:.4f}, q={best_info['q']:.4f}, j={best_info['j']:.4f}, q+j={best_info['qj']:.4f}"
    print(f'  [{label}] beta <= [{lo:.6f}, {hi:.6f}] ({inf_str}) [{time.time()-t_all:.1f}s]', flush=True)
    return lo, hi, best_info


def main():
    ctx = make_solver_context()

    print('\n=== PHASE 1: SINGLE-SHOT ABLATION AT c = 0.02449 (NO BINNING) ===', flush=True)
    M = 3197.0 / 20000.0
    for name, kw in [
        ('Dense + BCL Profile F(x) ONLY', dict(bcl_budget=1/25, m_lo=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=False)),
        ('Dense + BCL Deg D(c) ONLY', dict(bcl_budget=1/25, m_lo=M, use_imbalance=False, use_bcl_profile=False, use_bcl_deg=True)),
        ('Dense + BOTH BCL Profile + Deg', dict(bcl_budget=1/25, m_lo=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)),
        ('General + BOTH BCL Profile + Deg', dict(bcl_budget=2/47, m_hi=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)),
    ]:
        sv, info, dt, st = check_box_c(ctx, 0.02449, **kw)
        print(f'  c=0.02449 | {name:34s} | s={sv:+.3e} | {st} | {dt:.1f}s | info={info}', flush=True)

    print('\n=== PHASE 2: CRITICAL REGION (x, m)-BINNING (Track 4A: Imbalance Floor ONLY vs Track 4B: +BCL Profile+Deg) ===', flush=True)
    # Test the exact Round 3 worst-case box first: x in [0.375, 0.41], m in [0.17, 0.195]
    crit_boxes = [
        (0.35, 0.375, 0.15985, 0.185),
        (0.375, 0.40, 0.15985, 0.185),
        (0.375, 0.40, 0.185, 0.210),
        (0.40, 0.425, 0.15985, 0.185),
        (0.40, 0.425, 0.185, 0.210),
        (0.425, 0.45, 0.15985, 0.185),
    ]
    print('--- Track 4A: Pure (x, m)-binning + Imbalance Floor ONLY (at c=0.02449) ---', flush=True)
    for x0, x1, m0, m1 in crit_boxes:
        sv, info, dt, st = check_box_c(ctx, 0.02449, bcl_budget=1/25, x_lo=x0, x_hi=x1, m_lo=m0, m_hi=m1,
                                       use_imbalance=True, use_bcl_profile=False, use_bcl_deg=False)
        print(f'  Box x=[{x0:.3f},{x1:.3f}] m=[{m0:.4f},{m1:.3f}] | s={sv:+.3e} | {st} ({dt:.1f}s) | x={info["x"]:.4f} m={info["m"]:.4f} q+j={info["qj"]:.4f}' if info else f'  Box x=[{x0:.3f},{x1:.3f}] m=[{m0:.4f},{m1:.3f}] | {st}', flush=True)

    # Bisect the single-shot Dense + BOTH BCL Profile + Deg, and General + BOTH BCL Profile + Deg!
    print('\n=== PHASE 3: EXACT BISECTION OF SINGLE-SHOT FULL BCL (NO BINNING) ===', flush=True)
    bisect_box(ctx, 'Single-Shot Dense + BCL(F+D)', lo=0.020, hi=0.0255, steps=9,
               bcl_budget=1/25, m_lo=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)
    bisect_box(ctx, 'Single-Shot General + BCL(F+D)', lo=0.020, hi=0.0260, steps=9,
               bcl_budget=2/47, m_hi=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)


if __name__ == '__main__':
    main()
