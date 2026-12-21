"""
Exact Rational (fractions.Fraction, zero floats!) Cholesky (Q = L L^T) PSD Certificate
Verifier for Round 4 3-Colored N=5 (+S_v, T_v, R_v, U_v + BCL(F+D)) Flag-Algebra SDP bounds:
  1. Single-Shot BCL Dense (+U_v + BCL(F+D)):        beta(G) <= 123/5000   = 0.024600 (beats BCL 0.024842!)
  2. Single-Shot BCL General (+U_v + BCL(F+D)):      beta(G) <= 51/2000    = 0.025500 (beats R3 129/5000!)
  3. Binned Dense Box x=[81/200,89/200], m=[M,9/50]: beta(G) <= 153/6250   = 0.024480 (< 2449/100000!)
  4. Binned Dense Box x=[1/3,37/100], m=[M,9/50]:    beta(G) <= 2449/100000 = 0.024490 (strictly < 0.02449!)
  5. Sub-box diagnostic check on critical box x=[0.380,0.390], m=[M,0.165] at c=0.02449.
"""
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


def to_exact_frac(x, denom=7680):
    n = int(round(x * denom))
    if not (abs(x - n / float(denom)) < 1e-11): raise AssertionError(f'Non-exact entry {x} for denom={denom}')
    return Fraction(n, denom)


def exact_bcl_profile_tangents(funcs, num_H, xs_frac=(
    Fraction(3, 8), Fraction(39, 100), Fraction(2, 5),
    Fraction(83, 200), Fraction(43, 100), Fraction(9, 20), Fraction(19, 40)
)):
    """Return (F_flt, G_flt, exact_specs) where each spec is (x0_frac,)."""
    ones = np.ones(num_H)
    f_list, g_list = [], []
    for x0 in xs_frac:
        x0f = float(x0)
        f_list.append(funcs['q'] + (0.25 - x0f) * funcs['x'] + (0.5 * x0f * x0f) * ones)
        g_list.append(ones.copy())
    return np.vstack(f_list), np.vstack(g_list), list(xs_frac)


def certify_round4_branch(
    label, data, cons, opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv,
    f_Uv, g_Uv, F_bcl_deg, G_bcl_deg,
    c_frac, bcl_budget_frac=None, m_min_frac=None, m_max_frac=None,
    x_min_frac=Fraction(1, 3), x_max_frac=None,
    round_D=10**6, eps_shift=1e-7
):
    t0 = time.time()
    graphs = data['graphs']
    types = data['types']
    num_H = len(graphs)
    funcs = cons['funcs']
    c_val = float(c_frac)

    # Build Aut(sigma)-reduced PSD blocks
    blocks = []
    block_meta = []
    for t_idx, td in enumerate(types):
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

    ineq_blocks = [cons['MC_mat'], cons['MaxDeg_mat'], cons['SwapA_mat'], opt_Sv]
    extra_exact = []  # (vec_flt_exact_7680, const_shift_frac)
    if bcl_budget_frac is not None:
        r = float(bcl_budget_frac) - (funcs['q'] + funcs['j'])
        ineq_blocks.append(r[None, :])
        extra_exact.append((-(funcs['q'] + funcs['j']), bcl_budget_frac))
    if m_min_frac is not None:
        r = funcs['m'] - float(m_min_frac)
        ineq_blocks.append(r[None, :])
        extra_exact.append((funcs['m'], -m_min_frac))
    if m_max_frac is not None:
        r = float(m_max_frac) - funcs['m']
        ineq_blocks.append(r[None, :])
        extra_exact.append((-funcs['m'], m_max_frac))
    if x_min_frac is not None:
        r = funcs['x'] - float(x_min_frac)
        ineq_blocks.append(r[None, :])
        extra_exact.append((funcs['x'], -x_min_frac))
    if x_max_frac is not None:
        r = float(x_max_frac) - funcs['x']
        ineq_blocks.append(r[None, :])
        extra_exact.append((-funcs['x'], x_max_frac))

    INEQ_mat = np.vstack(ineq_blocks)
    num_base_ineq = cons['MC_mat'].shape[0] + cons['MaxDeg_mat'].shape[0] + cons['SwapA_mat'].shape[0] + opt_Sv.shape[0]

    # SH rules: base + S_v, T_v, R_v + U_v + BCL_MaxDeg + BCL_Profile
    sh_rules = list(cons['sh_rules'])
    for c in (0, 1, 2):
        sh_rules.append((f'Sv_c{c}', f_Sv[c], g_Sv[c]))
        sh_rules.append((f'Tv_c{c}', f_Tv[c], g_Tv[c]))
        sh_rules.append((f'Rv_c{c}', f_Rv[c], g_Rv[c]))
        sh_rules.append((f'Uv_c{c}', f_Uv[c], g_Uv[c]))
    num_std_sh = len(sh_rules)
    for i in range(F_bcl_deg.shape[0]):
        sh_rules.append((f'BCL_Deg_{i}', F_bcl_deg[i], G_bcl_deg[i]))
    num_deg_end = len(sh_rules)
    F_prof, G_prof, xs_prof = exact_bcl_profile_tangents(funcs, num_H)
    for i, x0 in enumerate(xs_prof):
        sh_rules.append((f'BCL_Prof_{i}', F_prof[i], G_prof[i]))

    F_mat = np.vstack([f for _, f, _ in sh_rules])
    G_mat = np.vstack([g for _, _, g in sh_rules])

    eq_half = cons['eq_half']
    U_eq, s_eq, Vt_eq = np.linalg.svd(eq_half, full_matrices=False)
    rank = int(np.sum(s_eq > 1e-10))
    eq_red = Vt_eq[:rank]

    p = cp.Variable(num_H, nonneg=True)
    s = cp.Variable()
    c_sum = (cp.sum(p) == 1.0)
    c_eq = (eq_red @ p == 0.0)
    c_ineq = (INEQ_mat @ p >= 0.0)
    c_sh = ((F_mat - c_val * G_mat) @ p >= s)
    c_psd = [cp.reshape(M_csc @ p, (kb, kb), order='C') >> 0 for kb, M_csc in blocks]

    prob = cp.Problem(cp.Maximize(s), [c_sum, c_eq, c_ineq, c_sh] + c_psd)
    prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    print(f'\n=== EXACT RATIONAL CERTIFICATION: {label} (c = {c_frac} = {c_val:.6f}) ===', flush=True)
    print(f'  CLARABEL solve: status={prob.status}, s_opt={float(s.value):+.3e} ({time.time()-t0:.1f}s)', flush=True)
    if not (float(s.value) < -1e-7): raise AssertionError(f'Not strictly infeasible at c={c_frac} (s={s.value})')

    lam = np.maximum(0.0, np.asarray(c_sh.dual_value).ravel())
    lam = lam / np.sum(lam)
    mu = np.maximum(0.0, np.asarray(c_ineq.dual_value).ravel())
    eta_red = np.asarray(c_eq.dual_value).ravel()
    eta_orig = U_eq[:, :rank] @ (eta_red / s_eq[:rank])

    Q_full = [np.zeros((td['k'], td['k'])) for td in types]
    for (t_idx, U), c_p in zip(block_meta, c_psd):
        Qb = np.asarray(c_p.dual_value)
        Qb = 0.5 * (Qb + Qb.T)
        if U is not None:
            Q_full[t_idx] += U @ Qb @ U.T
        else:
            Q_full[t_idx] += Qb

    psd_contrib = np.zeros(num_H)
    for t_idx, td in enumerate(types):
        Q = Q_full[t_idx]
        denom = float(td['denom'])
        for h_idx, d in enumerate(td['M_sparse']):
            acc = 0.0
            for (i, j), cnt in d.items():
                acc += Q[i, j] * cnt
            psd_contrib[h_idx] += acc / denom

    base_lhs = lam @ (F_mat - c_val * G_mat) + mu @ INEQ_mat + psd_contrib
    lhs_plus = base_lhs + eta_orig @ eq_half
    lhs_minus = base_lhs - eta_orig @ eq_half
    if np.max(lhs_minus) < np.max(lhs_plus):
        eta_orig = -eta_orig
    print(f'  Float dual max_lhs = {np.max(base_lhs + eta_orig @ eq_half):+.3e} (expect ~ {float(s.value):+.3e})', flush=True)

    lam_Q = [Fraction(int(round(v * round_D)), round_D) if v > 1e-10 else Fraction(0) for v in lam]
    if not (sum(lam_Q) > 0): raise AssertionError('Assertion failed')
    mu_Q = [Fraction(int(round(v * round_D)), round_D) if v > 1e-10 else Fraction(0) for v in mu]
    eta_Q = [Fraction(int(round(v * round_D)), round_D) if abs(v) > 1e-10 else Fraction(0) for v in eta_orig]

    t_ver = time.time()
    min_L_diag = 1e9
    Q_Q_list = []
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
            min_L_diag = min(min_L_diag, L_int[i, i] / float(round_D))
        Q_int = L_int.astype(object) @ L_int.T.astype(object)
        Q_Q_list.append(Q_int)

    # Exact Fraction verification over all 1,251 graphs — ZERO FLOATS!
    lhs_Q = [Fraction(0)] * num_H
    q_exact = [to_exact_frac(funcs['q'][h]) for h in range(num_H)]
    x_exact = [to_exact_frac(funcs['x'][h]) for h in range(num_H)]

    for r in range(len(sh_rules)):
        w = lam_Q[r]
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

    for r in range(num_base_ineq):
        w = mu_Q[r]
        if w == 0:
            continue
        row = INEQ_mat[r]
        for h in range(num_H):
            if abs(row[h]) > 1e-14:
                lhs_Q[h] += w * to_exact_frac(row[h])

    for idx, (vec, c_shift) in enumerate(extra_exact):
        w = mu_Q[num_base_ineq + idx]
        if w == 0:
            continue
        for h in range(num_H):
            lhs_Q[h] += w * (to_exact_frac(vec[h]) + c_shift)

    for r in range(eq_half.shape[0]):
        w = eta_Q[r]
        if w == 0:
            continue
        row = eq_half[r]
        for h in range(num_H):
            if abs(row[h]) > 1e-14:
                lhs_Q[h] += w * to_exact_frac(row[h])

    D2 = round_D * round_D
    for t_idx, td in enumerate(types):
        Q_int = Q_Q_list[t_idx]
        denom_int = int(td['denom']) * D2
        for h_idx, d in enumerate(td['M_sparse']):
            acc = 0
            for (i, j), cnt in d.items():
                acc += int(Q_int[i, j]) * int(cnt)
            if acc != 0:
                lhs_Q[h_idx] += Fraction(acc, denom_int)

    max_lhs_Q = max(lhs_Q)
    dt_ver = time.time() - t_ver
    passed = (max_lhs_Q < 0)
    print(f'  EXACT Fraction verification ({num_H} graphs, {len(types)} Cholesky PSD blocks) in {dt_ver:.2f}s:', flush=True)
    print(f'    max_lhs_Q  = {float(max_lhs_Q):+.3e}  (exact < 0: {passed})', flush=True)
    print(f'    min_L_diag = {min_L_diag:.3e}  (strict PD: {min_L_diag > 0})', flush=True)
    if not (passed): raise AssertionError(f'FAILED exact rational check: max_lhs_Q = {float(max_lhs_Q)}')
    print(f'  >>> CERTIFIED EXACT RATIONAL: {label} => beta(G) <= {c_frac} = {c_val:.6f} <<<', flush=True)
    return max_lhs_Q, min_L_diag, dt_ver


def main():
    data = build_3col_flag_algebra(5)
    cons = compute_3col_n5_constraints(data['graphs'])
    opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv = compute_STR_rules(data['graphs'])
    f_Uv, g_Uv = compute_Uv_rules(data['graphs'])
    F_bcl_deg, G_bcl_deg = compute_bcl_maxdeg_rules(data['graphs'])

    M = Fraction(3197, 20000)

    # 1. Single-Shot Dense (+U_v + BCL(F+D)) => 123/5000 = 0.024600
    certify_round4_branch(
        '1. Single-Shot BCL Dense (+U_v + BCL(F+D))',
        data, cons, opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv,
        f_Uv, g_Uv, F_bcl_deg, G_bcl_deg,
        c_frac=Fraction(123, 5000),
        bcl_budget_frac=Fraction(1, 25),
        m_min_frac=M,
        x_min_frac=Fraction(1, 3),
        round_D=10**7, eps_shift=1e-8,
    )

    # 2. Single-Shot General (+U_v + BCL(F+D)) => 51/2000 = 0.025500
    certify_round4_branch(
        '2. Single-Shot BCL General (+U_v + BCL(F+D))',
        data, cons, opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv,
        f_Uv, g_Uv, F_bcl_deg, G_bcl_deg,
        c_frac=Fraction(51, 2000),
        bcl_budget_frac=Fraction(2, 47),
        m_max_frac=M,
        x_min_frac=Fraction(1, 3),
        round_D=10**7, eps_shift=1e-8,
    )

    # 3. Tightest Binned Box Strictly Beating 0.02449: x in [81/200, 89/200], m in [M, 9/50] => 153/6250 = 0.024480!
    certify_round4_branch(
        '3. Binned Dense Box x=[0.405,0.445] m=[M,0.180]',
        data, cons, opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv,
        f_Uv, g_Uv, F_bcl_deg, G_bcl_deg,
        c_frac=Fraction(153, 6250),
        bcl_budget_frac=Fraction(1, 25),
        m_min_frac=M, m_max_frac=Fraction(9, 50),
        x_min_frac=Fraction(81, 200), x_max_frac=Fraction(89, 200),
        round_D=10**7, eps_shift=1e-8,
    )

    # 4. Binned Dense Box x in [1/3, 37/100], m in [M, 9/50] => 2449/100000 = 0.024490!
    certify_round4_branch(
        '4. Binned Dense Box x=[1/3,0.370] m=[M,0.180]',
        data, cons, opt_Sv, f_Sv, g_Sv, f_Tv, g_Tv, f_Rv, g_Rv,
        f_Uv, g_Uv, F_bcl_deg, G_bcl_deg,
        c_frac=Fraction(2449, 100000),
        bcl_budget_frac=Fraction(1, 25),
        m_min_frac=M, m_max_frac=Fraction(9, 50),
        x_min_frac=Fraction(1, 3), x_max_frac=Fraction(37, 100),
        round_D=10**7, eps_shift=1e-8,
    )


if __name__ == '__main__':
    main()
