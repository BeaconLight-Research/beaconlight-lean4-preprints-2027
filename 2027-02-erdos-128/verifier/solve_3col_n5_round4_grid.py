r"""
Round 4 Grid: U_v exact degree-5 pure-Y neighborhood completion + Full 5x4 (x, m)-binned
Dense Branch Sweep for 3-Colored N=5 Flag-Algebra SDP.
"""
import itertools
import time
import numpy as np
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import build_3col_flag_algebra, blowup_density_vector
from solve_3col_n5_round4 import (
    make_solver_context,
    check_box_c,
    bisect_box,
)


def compute_Uv_rules(graphs):
    r"""
    Exact degree-5 pure-Y neighborhood completion half:
      U_v = N_Y(v) U rand_{1/2 - d_Y(v)}(Y \ N_Y(v))
    Valid for EVERY vertex v in V since 0 <= d_Y(v) <= d(v) <= 1/2 <= y.
    Multiply e(U_v) >= c by (y - d_Y(v))^2:
      (y - d_Y(v))*(1/2 - d_Y(v)) * e(N_Y(v), Y \ N_Y(v))
      + (1/2 - d_Y(v))^2 * e(Y \ N_Y(v))
      - c * (y - d_Y(v))^2 >= 0.
    """
    t0 = time.time()
    num_H = len(graphs)
    perms5 = list(itertools.permutations(range(5)))
    n_perms = float(len(perms5))

    f_Uv = np.zeros((3, num_H))
    g_Uv = np.zeros((3, num_H))

    for h_idx, (HA, Hc) in enumerate(graphs):
        for p0, p1, p2, p3, p4 in perms5:
            vc = Hc[p0]
            yn1 = 1 if (Hc[p1] in (1, 2) and not HA[p0][p1]) else 0
            yn2 = 1 if (Hc[p2] in (1, 2) and not HA[p0][p2]) else 0

            if yn1 and yn2:
                g_Uv[vc, h_idx] += 1.0 / n_perms

            if not HA[p3][p4]:
                continue

            c3, c4 = Hc[p3], Hc[p4]
            e03, e04 = HA[p0][p3], HA[p0][p4]
            ny3 = 1 if (c3 in (1, 2) and e03) else 0
            ny4 = 1 if (c4 in (1, 2) and e04) else 0
            yn3 = 1 if (c3 in (1, 2) and not e03) else 0
            yn4 = 1 if (c4 in (1, 2) and not e04) else 0

            is_ny_yn = 1 if ((ny3 and yn4) or (ny4 and yn3)) else 0
            is_yn_yn = 1 if (yn3 and yn4) else 0
            if not (is_ny_yn or is_yn_yn):
                continue

            u1 = 0.5 - (1.0 if (Hc[p1] in (1, 2) and HA[p0][p1]) else 0.0)
            u2 = 0.5 - (1.0 if (Hc[p2] in (1, 2) and HA[p0][p2]) else 0.0)
            f_Uv[vc, h_idx] += 0.5 * (yn1 * u2 * is_ny_yn + u1 * u2 * is_yn_yn) / n_perms

    print(f'Computed U_v exact degree-5 rules in {time.time()-t0:.2f}s', flush=True)
    return f_Uv, g_Uv


def main():
    ctx = make_solver_context()
    data = build_3col_flag_algebra(5)
    f_Uv, g_Uv = compute_Uv_rules(data['graphs'])

    # Verify U_v on C5!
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
    mv = float(np.min((f_Uv - 0.02 * g_Uv) @ p_c5))
    print(f'  C5 sanity min(U_v@0.02) = {mv:.3e}', flush=True)
    if not (mv > -1e-12): raise AssertionError(f'U_v failed C5 check: {mv}')
    print('  U_v PASSED C5 SANITY CHECK!', flush=True)

    # Add U_v to F_base / G_base
    ctx['F_base'] = np.vstack([ctx['F_base'], f_Uv])
    ctx['G_base'] = np.vstack([ctx['G_base'], g_Uv])

    M = 3197.0 / 20000.0
    TARGET = 2449.0 / 100000.0

    print('\n=== PHASE A: SINGLE-SHOT WITH U_v + BCL(F+D) ===', flush=True)
    for name, kw in [
        ('Single-Shot Dense + BCL(F+D) + U_v', dict(bcl_budget=1/25, m_lo=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)),
        ('Single-Shot General + BCL(F+D) + U_v', dict(bcl_budget=2/47, m_hi=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)),
    ]:
        sv, info, dt, st = check_box_c(ctx, TARGET, **kw)
        print(f'  c=0.02449 | {name:38s} | s={sv:+.3e} | {st} ({dt:.1f}s) | info={info}', flush=True)

    bisect_box(ctx, 'Single-Shot Dense + BCL(F+D) + U_v', lo=0.020, hi=0.0250, steps=10,
               bcl_budget=1/25, m_lo=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)
    bisect_box(ctx, 'Single-Shot General + BCL(F+D) + U_v', lo=0.022, hi=0.0255, steps=10,
               bcl_budget=2/47, m_hi=M, use_imbalance=False, use_bcl_profile=True, use_bcl_deg=True)

    print('\n=== PHASE B: FULL 5x4 (x, m)-BINNED DENSE BRANCH SWEEP AT c = 0.02449 ===', flush=True)
    x_edges = [0.25, 1.0/3.0, 0.370, 0.405, 0.445, 0.50]
    m_edges = [M, 0.180, 0.205, 0.228, 0.250]

    # Order boxes: critical region first!
    box_list = []
    for xi in range(len(x_edges) - 1):
        for mi in range(len(m_edges) - 1):
            box_list.append((x_edges[xi], x_edges[xi+1], m_edges[mi], m_edges[mi+1]))

    results_4b = []
    for x0, x1, m0, m1 in box_list:
        use_prof = (x0 >= 1.0/3.0 - 1e-12)
        sv, info, dt, st = check_box_c(
            ctx, TARGET, bcl_budget=1/25,
            x_lo=x0, x_hi=x1, m_lo=m0, m_hi=m1,
            use_imbalance=True, use_bcl_profile=use_prof, use_bcl_deg=True,
        )
        verdict = 'BEATS_0.02449' if sv < -1e-7 else 'FEASIBLE_AT_0.02449'
        inf_str = f"x={info['x']:.4f} m={info['m']:.4f} q={info['q']:.4f} j={info['j']:.4f} q+j={info['qj']:.4f}" if info else 'infeasible'
        print(f'  [4B] x=[{x0:.4f},{x1:.4f}] m=[{m0:.5f},{m1:.3f}] | s={sv:+.3e} | {verdict:19s} | {st} ({dt:.1f}s) | {inf_str}', flush=True)
        results_4b.append((sv, x0, x1, m0, m1, use_prof, info))

    # Bisect the top 3 tightest (highest s) boxes!
    results_4b.sort(key=lambda t: t[0], reverse=True)
    print('\n=== PHASE C: BISECTION OF TOP 3 TIGHTEST DENSE BOXES (Track 4B) ===', flush=True)
    for sv, x0, x1, m0, m1, use_prof, _ in results_4b[:3]:
        bisect_box(
            ctx, f'4B x=[{x0:.4f},{x1:.4f}] m=[{m0:.5f},{m1:.3f}]',
            lo=0.020, hi=0.0252, steps=10,
            bcl_budget=1/25, x_lo=x0, x_hi=x1, m_lo=m0, m_hi=m1,
            use_imbalance=True, use_bcl_profile=use_prof, use_bcl_deg=True,
        )

    print('\n=== PHASE D: TRACK 4A BISECTION ON WORST-CASE CRITICAL BOX (Imbalance Floor ONLY, no F(x)/D(c)) ===', flush=True)
    bisect_box(
        ctx, '4A x=[0.370,0.405] m=[0.15985,0.180] (ImbFloor ONLY)',
        lo=0.023, hi=0.0256, steps=9,
        bcl_budget=1/25, x_lo=0.370, x_hi=0.405, m_lo=M, m_hi=0.180,
        use_imbalance=True, use_bcl_profile=False, use_bcl_deg=False,
    )


if __name__ == '__main__':
    main()
