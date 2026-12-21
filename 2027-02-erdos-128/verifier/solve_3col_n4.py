"""
Round 3: 3-Colored N=4 Flag-Algebra SDP for Erdos #128.
Colors: 0 = X, 1 = Y_low, 2 = Y_high, with S = X U Y_low, |S| = |Y_high| = 1/2.
Tests both:
  - Model A: Y_low minimizes e(X U Y_low) => d_S(v) >= d_S(u) for u in Y_low, v in Y_high
  - Model B: Y_low minimizes e(X, Y_low)  => d_X(v) >= d_X(u) for u in Y_low, v in Y_high
across Zero-Input, BCL General (q+j <= 2/47, m <= 3197/20000), and BCL Dense (q+j <= 1/25, m >= 3197/20000).
"""
import itertools
import time
import numpy as np
try:
    import scipy.sparse as sp
except ImportError:
    sp = None
try:
    import cvxpy as cp
except ImportError:
    cp = None

from flag_algebra_3col import (
    build_3col_flag_algebra,
    canon_3col_unlabeled,
    canon_3col_flag,
    enum_3col_graphs,
    enum_3col_flags,
    get_involution_basis,
    blowup_density_vector,
)


def build_psd_blocks(data):
    num_H = len(data["graphs"])
    blocks = []
    for td in data["types"]:
        k = td["k"]
        denom = float(td["denom"])
        inv_perm = td["aut_flag_perm"]
        if inv_perm is not None:
            Up, Um = get_involution_basis(inv_perm)
            for U in (Up, Um):
                kb = U.shape[1]
                if kb == 0:
                    continue
                rows, cols, vals = [], [], []
                for h_idx, d in enumerate(td["M_sparse"]):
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
        else:
            rows, cols, vals = [], [], []
            for h_idx, d in enumerate(td["M_sparse"]):
                for (i, j), cnt in d.items():
                    v = cnt / denom
                    if abs(v) > 1e-14:
                        rows.append(i * k + j)
                        cols.append(h_idx)
                        vals.append(v)
            blocks.append((k, sp.csc_matrix((vals, (rows, cols)), shape=(k * k, num_H))))
    return blocks


def deduplicate_rows(M):
    keep = []
    seen = set()
    for r in range(M.shape[0]):
        row = M[r]
        nrm = np.max(np.abs(row))
        if nrm < 1e-12:
            continue
        key = tuple(np.round(row / nrm, 8))
        if key not in seen:
            seen.add(key)
            keep.append(row)
    return np.vstack(keep) if keep else np.zeros((0, M.shape[1]))


def compute_3col_n4_constraints(graphs):
    t0 = time.time()
    num_H = len(graphs)
    perms4 = list(itertools.permutations(range(4)))
    n_perms = float(len(perms4))  # 24.0
    n_pairs = 12.0  # 4 * 3

    funcs = {k: np.zeros(num_H) for k in ["x", "y1", "y2", "q", "j", "b", "m", "eS", "eY2"]}

    F2 = enum_3col_graphs(2)
    f2_map = {canon_3col_unlabeled(A, c): i for i, (A, c) in enumerate(F2)}
    nF2 = len(F2)  # 12

    F3 = enum_3col_graphs(3)
    f3_map = {canon_3col_unlabeled(A, c): i for i, (A, c) in enumerate(F3)}
    nF3 = len(F3)  # 46

    F2_1r = [enum_3col_flags([[0]], [c], 2) for c in (0, 1, 2)]
    f2_1r_map = [{canon_3col_flag(A, col, 1): i for i, (A, col) in enumerate(F2_1r[c])} for c in (0, 1, 2)]
    nF2_1r = [len(F2_1r[c]) for c in (0, 1, 2)]

    F3_1r = [enum_3col_flags([[0]], [c], 3) for c in (0, 1, 2)]
    f3_1r_map = [{canon_3col_flag(A, col, 1): i for i, (A, col) in enumerate(F3_1r[c])} for c in (0, 1, 2)]
    nF3_1r = [len(F3_1r[c]) for c in (0, 1, 2)]

    F3_2r = {euv: enum_3col_flags([[0, euv], [euv, 0]], [1, 2], 3) for euv in (0, 1)}
    f3_2r_map = {euv: {canon_3col_flag(A, col, 2): i for i, (A, col) in enumerate(F3_2r[euv])} for euv in (0, 1)}
    nF3_2r = {euv: len(F3_2r[euv]) for euv in (0, 1)}

    eq_half = np.zeros((nF3, num_H))
    mc_local = [np.zeros((nF3_1r[c], num_H)) for c in (0, 1, 2)]
    mc_glob_nb = [np.zeros((nF2_1r[c], num_H)) for c in (0, 1, 2)]
    mc_one_sw = [[np.zeros((nF2_1r[c], num_H)) for _ in (0, 1)] for c in (0, 1, 2)]
    mc_edge_sw = {(cu, cv, t): np.zeros(num_H) for cu in (0, 1, 2) for cv in (0, 1, 2) for t in (0, 1)}

    max_deg = [np.zeros((nF3_1r[c], num_H)) for c in (0, 1, 2)]

    swap_A = {euv: np.zeros((nF3_2r[euv], num_H)) for euv in (0, 1)}
    swap_B = {euv: np.zeros((nF3_2r[euv], num_H)) for euv in (0, 1)}
    rand_Y_A = np.zeros(num_H)

    f_eS_lift = np.zeros((nF2, num_H))
    g_eS_lift = np.zeros((nF2, num_H))
    f_eY2_lift = np.zeros((nF2, num_H))
    g_eY2_lift = np.zeros((nF2, num_H))
    f_m4_lift = np.zeros((nF2, num_H))
    g_m4_lift = np.zeros((nF2, num_H))
    f_A2 = [np.zeros((nF2_1r[c], num_H)) for c in (0, 1, 2)]
    g_A2 = [np.zeros((nF2_1r[c], num_H)) for c in (0, 1, 2)]

    for h_idx, (HA, Hc) in enumerate(graphs):
        funcs["x"][h_idx] = sum(1 for c in Hc if c == 0) / 4.0
        funcs["y1"][h_idx] = sum(1 for c in Hc if c == 1) / 4.0
        funcs["y2"][h_idx] = sum(1 for c in Hc if c == 2) / 4.0

        q_c = j_c = b_c = eS_c = eY2_c = 0
        for i in range(4):
            si = 0 if Hc[i] == 0 else 1
            for j in range(4):
                if i == j or not HA[i][j]:
                    continue
                sj = 0 if Hc[j] == 0 else 1
                if si == 0 and sj == 0:
                    q_c += 1
                elif si == 1 and sj == 1:
                    j_c += 1
                else:
                    b_c += 1
                if Hc[i] in (0, 1) and Hc[j] in (0, 1):
                    eS_c += 1
                if Hc[i] == 2 and Hc[j] == 2:
                    eY2_c += 1

        funcs["q"][h_idx] = q_c / (2.0 * n_pairs)
        funcs["j"][h_idx] = j_c / (2.0 * n_pairs)
        funcs["b"][h_idx] = b_c / (2.0 * n_pairs)
        funcs["m"][h_idx] = (q_c + j_c + b_c) / (2.0 * n_pairs)
        funcs["eS"][h_idx] = eS_c / (2.0 * n_pairs)
        funcs["eY2"][h_idx] = eY2_c / (2.0 * n_pairs)

        for v in range(4):
            rem = [w for w in range(4) if w != v]
            FA = [[HA[u][w] for w in rem] for u in rem]
            Fc = [Hc[u] for u in rem]
            fi = f3_map[canon_3col_unlabeled(FA, Fc)]
            eq_half[fi, h_idx] += (1.0 if Hc[v] in (0, 1) else -1.0) / 4.0

        f2_u_cache = {}
        f2_1r_cache = {}
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                FA2 = [[0, HA[i][j]], [HA[i][j], 0]]
                Fc2 = [Hc[i], Hc[j]]
                f2_u_cache[(i, j)] = f2_map[canon_3col_unlabeled(FA2, Fc2)]
                f2_1r_cache[(i, j)] = f2_1r_map[Hc[i]][canon_3col_flag(FA2, Fc2, 1)]

        f3_1r_cache = {}
        for v in range(4):
            vc = Hc[v]
            rem = [w for w in range(4) if w != v]
            for w1, w2 in itertools.combinations(rem, 2):
                verts = [v, w1, w2]
                FA3 = [[HA[a][b] for b in verts] for a in verts]
                Fc3 = [Hc[a] for a in verts]
                idx3 = f3_1r_map[vc][canon_3col_flag(FA3, Fc3, 1)]
                f3_1r_cache[(v, w1, w2)] = idx3
                f3_1r_cache[(v, w2, w1)] = idx3

        f3_2r_cache = {}
        for u in range(4):
            if Hc[u] != 1:
                continue
            for v in range(4):
                if v == u or Hc[v] != 2:
                    continue
                euv = HA[u][v]
                for z in range(4):
                    if z == u or z == v:
                        continue
                    verts = [u, v, z]
                    FA3 = [[HA[a][b] for b in verts] for a in verts]
                    Fc3 = [Hc[a] for a in verts]
                    f3_2r_cache[(u, v, z)] = f3_2r_map[euv][canon_3col_flag(FA3, Fc3, 2)]

        sides = [0 if c == 0 else 1 for c in Hc]

        for p0, p1, p2, p3 in perms4:
            vc = Hc[p0]
            fi3 = f3_1r_cache[(p0, p2, p3)]
            if HA[p0][p1]:
                sgn = 1.0 if sides[p0] != sides[p1] else -1.0
                mc_local[vc][fi3, h_idx] += sgn / n_perms
            max_deg[vc][fi3, h_idx] += (0.5 - HA[p0][p1]) / n_perms

            fi2 = f2_1r_cache[(p0, p1)]
            if HA[p2][p3]:
                orig_cut = 1 if sides[p2] != sides[p3] else 0
                nb_cut = 1 if HA[p0][p2] != HA[p0][p3] else 0
                mc_glob_nb[vc][fi2, h_idx] += 0.5 * (orig_cut - nb_cut) / n_perms
                for t in (0, 1):
                    s2 = t if HA[p0][p2] else sides[p2]
                    s3 = t if HA[p0][p3] else sides[p3]
                    sw_cut = 1 if s2 != s3 else 0
                    mc_one_sw[vc][t][fi2, h_idx] += 0.5 * (orig_cut - sw_cut) / n_perms
                if not HA[p0][p2] and not HA[p0][p3]:
                    f_A2[vc][fi2, h_idx] += 0.5 / n_perms
            if not HA[p0][p2] and not HA[p0][p3]:
                g_A2[vc][fi2, h_idx] += 4.0 / n_perms

            if HA[p0][p1] and HA[p2][p3]:
                orig_cut = 1 if sides[p2] != sides[p3] else 0
                cu, cv = Hc[p0], Hc[p1]
                for t in (0, 1):
                    s2 = t if HA[p0][p2] else ((1 - t) if HA[p1][p2] else sides[p2])
                    s3 = t if HA[p0][p3] else ((1 - t) if HA[p1][p3] else sides[p3])
                    sw_cut = 1 if s2 != s3 else 0
                    mc_edge_sw[(cu, cv, t)][h_idx] += 0.5 * (orig_cut - sw_cut) / n_perms

            if Hc[p0] == 1 and Hc[p1] == 2:
                euv = HA[p0][p1]
                fi2r = f3_2r_cache[(p0, p1, p3)]
                diff = HA[p1][p2] - HA[p0][p2]
                if diff != 0:
                    if Hc[p2] in (0, 1):
                        swap_A[euv][fi2r, h_idx] += diff / n_perms
                    if Hc[p2] == 0:
                        swap_B[euv][fi2r, h_idx] += diff / n_perms

            if HA[p2][p3]:
                in_y_0 = 1 if Hc[p0] in (1, 2) else 0
                in_y_1 = 1 if Hc[p1] in (1, 2) else 0
                in_y1_0 = 1 if Hc[p0] == 1 else 0
                in_y1_1 = 1 if Hc[p1] == 1 else 0
                is_b = 1 if sides[p2] != sides[p3] else 0
                is_j = 1 if (sides[p2] == 1 and sides[p3] == 1) else 0
                is_e01_11 = 1 if (Hc[p2] in (0, 1) and Hc[p3] in (0, 1) and not (Hc[p2] == 0 and Hc[p3] == 0)) else 0
                val_ry = 0.5 * (in_y_0 * in_y1_1 * is_b + in_y1_0 * in_y1_1 * is_j - in_y_0 * in_y_1 * is_e01_11)
                rand_Y_A[h_idx] += val_ry / n_perms

            fi_u2 = f2_u_cache[(p2, p3)]
            g_eS_lift[fi_u2, h_idx] += 1.0 / n_perms
            g_eY2_lift[fi_u2, h_idx] += 1.0 / n_perms
            g_m4_lift[fi_u2, h_idx] += 1.0 / n_perms
            if HA[p0][p1]:
                f_m4_lift[fi_u2, h_idx] += (0.5 * 0.25) / n_perms
                if Hc[p0] in (0, 1) and Hc[p1] in (0, 1):
                    f_eS_lift[fi_u2, h_idx] += 0.5 / n_perms
                if Hc[p0] == 2 and Hc[p1] == 2:
                    f_eY2_lift[fi_u2, h_idx] += 0.5 / n_perms

    mc_rows = []
    for c in (0, 1, 2):
        mc_rows.append(mc_local[c])
        mc_rows.append(mc_glob_nb[c])
        mc_rows.append(mc_one_sw[c][0])
        mc_rows.append(mc_one_sw[c][1])
    for v in mc_edge_sw.values():
        mc_rows.append(v.reshape(1, -1))
    MC_mat = deduplicate_rows(np.vstack(mc_rows))
    MaxDeg_mat = deduplicate_rows(np.vstack(max_deg))
    SwapA_mat = deduplicate_rows(np.vstack([swap_A[0], swap_A[1], rand_Y_A.reshape(1, -1)]))
    SwapB_mat = deduplicate_rows(np.vstack([swap_B[0], swap_B[1]]))

    sh_rules = []
    for i in range(nF2):
        sh_rules.append((f"eS_F2_{i}", f_eS_lift[i], g_eS_lift[i]))
        sh_rules.append((f"eY2_F2_{i}", f_eY2_lift[i], g_eY2_lift[i]))
        sh_rules.append((f"m4_F2_{i}", f_m4_lift[i], g_m4_lift[i]))
    for c in (0, 1, 2):
        for i in range(nF2_1r[c]):
            sh_rules.append((f"A2_c{c}_{i}", f_A2[c][i], g_A2[c][i]))

    print(f"Computed N=4 constraints in {time.time()-t0:.2f}s: "
          f"eq_half={eq_half.shape[0]}, MC={MC_mat.shape[0]}, MaxDeg={MaxDeg_mat.shape[0]}, "
          f"SwapA={SwapA_mat.shape[0]}, SwapB={SwapB_mat.shape[0]}, SH_rules={len(sh_rules)}", flush=True)
    return {
        "funcs": funcs,
        "eq_half": eq_half,
        "MC_mat": MC_mat,
        "MaxDeg_mat": MaxDeg_mat,
        "SwapA_mat": SwapA_mat,
        "SwapB_mat": SwapB_mat,
        "sh_rules": sh_rules,
    }


def verify_on_c5(data, cons_dict):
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
    p_c5 = blowup_density_vector(4, data["graphs"], adj_c5, col_c5, wt_c5)
    f = cons_dict["funcs"]
    print("\n--- C5 Blowup Sanity Verification ---")
    print(f"  x={f['x']@p_c5:.6f}, y1={f['y1']@p_c5:.6f}, y2={f['y2']@p_c5:.6f}, "
          f"q={f['q']@p_c5:.6f}, j={f['j']@p_c5:.6f}, b={f['b']@p_c5:.6f}, m={f['m']@p_c5:.6f}")
    print(f"  eS={f['eS']@p_c5:.6f} (expect 0.02), eY2={f['eY2']@p_c5:.6f} (expect 0.02)")
    print(f"  max|eq_half @ p_c5| = {np.max(np.abs(cons_dict['eq_half'] @ p_c5)):.3e}")
    print(f"  min(MC @ p_c5)      = {np.min(cons_dict['MC_mat'] @ p_c5):.3e}")
    print(f"  min(MaxDeg @ p_c5)  = {np.min(cons_dict['MaxDeg_mat'] @ p_c5):.3e}")
    print(f"  min(SwapA @ p_c5)   = {np.min(cons_dict['SwapA_mat'] @ p_c5):.3e}")
    print(f"  min(SwapB @ p_c5)   = {np.min(cons_dict['SwapB_mat'] @ p_c5):.3e}")
    min_sh = min((fv @ p_c5) - 0.02 * (gv @ p_c5) for _, fv, gv in cons_dict["sh_rules"])
    print(f"  min(SH_rule(c=0.02) @ p_c5) = {min_sh:.3e}")
    if not (np.max(np.abs(cons_dict["eq_half"] @ p_c5)) < 1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["MC_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["MaxDeg_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["SwapA_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["SwapB_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (min_sh > -1e-12): raise AssertionError('Assertion failed')
    print("  ALL C5 CHECKS PASSED!\n", flush=True)


def solve_beta_3col(label, num_H, blocks, cons_dict, swap_mat, bcl_budget=None, m_min=None, m_max=None,
                    use_sh_lifts=True, lo=0.020, hi=0.032, steps=14):
    funcs = cons_dict["funcs"]
    F_mat = np.vstack([f for _, f, _ in cons_dict["sh_rules"]])
    G_mat = np.vstack([g for _, _, g in cons_dict["sh_rules"]])

    def check_c(c):
        p = cp.Variable(num_H, nonneg=True)
        s = cp.Variable()
        cons = [
            cp.sum(p) == 1.0,
            cons_dict["eq_half"] @ p == 0.0,
            cons_dict["MC_mat"] @ p >= 0.0,
            cons_dict["MaxDeg_mat"] @ p >= 0.0,
            swap_mat @ p >= 0.0,
            (funcs["eS"] - c) @ p >= s,
            (funcs["eY2"] - c) @ p >= s,
        ]
        if use_sh_lifts:
            cons.append((F_mat - c * G_mat) @ p >= s)
        if bcl_budget is not None:
            cons.append((funcs["q"] + funcs["j"]) @ p <= bcl_budget)
        if m_min is not None:
            cons.append(funcs["m"] @ p >= m_min)
        if m_max is not None:
            cons.append(funcs["m"] @ p <= m_max)
        for kb, M_csc in blocks:
            cons.append(cp.reshape(M_csc @ p, (kb, kb), order="C") >> 0)
        prob = cp.Problem(cp.Maximize(s), cons)
        prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
            return -1.0, None
        return float(s.value), p.value

    t0 = time.time()
    last_pv = None
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        sv, pv = check_c(mid)
        if sv >= -1e-7:
            lo = mid
            if pv is not None:
                last_pv = pv
        else:
            hi = mid
    dt = time.time() - t0
    info = ""
    if last_pv is not None:
        info = (f" | extremal: m={funcs['m']@last_pv:.5f}, x={funcs['x']@last_pv:.5f}, "
                f"y1={funcs['y1']@last_pv:.5f}, q+j={(funcs['q']+funcs['j'])@last_pv:.5f}, "
                f"eS={funcs['eS']@last_pv:.5f}, eY2={funcs['eY2']@last_pv:.5f}")
    print(f"[{label}] beta(G) <= [{lo:.6f}, {hi:.6f}] ({dt:.2f}s){info}", flush=True)
    return lo, hi


def main():
    data = build_3col_flag_algebra(4)
    cons = compute_3col_n4_constraints(data["graphs"])
    verify_on_c5(data, cons)
    blocks = build_psd_blocks(data)
    num_H = len(data["graphs"])

    for mname, smat in [("Model A (opt S: d_S(v)>=d_S(u))", cons["SwapA_mat"]),
                        ("Model B (d_X-thresh: d_X(v)>=d_X(u))", cons["SwapB_mat"])]:
        print(f"================ {mname} ================", flush=True)
        solve_beta_3col(f"{mname} | Zero-Input", num_H, blocks, cons, smat, lo=0.020, hi=0.035, steps=14)
        solve_beta_3col(f"{mname} | BCL General (q+j<=2/47, m<=0.15985)", num_H, blocks, cons, smat,
                        bcl_budget=2.0/47.0, m_max=3197.0/20000.0, lo=0.020, hi=0.032, steps=14)
        solve_beta_3col(f"{mname} | BCL Dense   (q+j<=1/25, m>=0.15985)", num_H, blocks, cons, smat,
                        bcl_budget=1.0/25.0, m_min=3197.0/20000.0, lo=0.020, hi=0.032, steps=14)


if __name__ == "__main__":
    main()
