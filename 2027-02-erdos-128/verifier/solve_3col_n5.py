"""
Round 3: Full 3-Colored N=5 Flag-Algebra SDP for Erdos #128 (Model A: Optimal S = X U Y_low).
|F_5^(3)| = 1251, 49 types (Aut(sigma) block-diagonalized), 222 exact half-size equalities.
Tests:
  1. Zero external inputs
  2. BCL General branch (q+j <= 2/47, m <= 3197/20000)
  3. BCL Dense branch   (q+j <= 1/25, m >= 3197/20000)
"""
import itertools
import os
import pickle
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
from solve_3col_n4 import build_psd_blocks, deduplicate_rows

CONS_CACHE_N5 = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".cache", "3col_n5_constraints.pkl")


def compute_3col_n5_constraints(graphs, force_rebuild=False):
    if not force_rebuild and os.path.exists(CONS_CACHE_N5):
        t0 = time.time()
        with open(CONS_CACHE_N5, "rb") as f:
            res = pickle.load(f)
        print(f"Loaded 3-col N=5 constraints cache in {time.time()-t0:.2f}s", flush=True)
        return res

    t0 = time.time()
    N = 5
    num_H = len(graphs)
    perms5 = list(itertools.permutations(range(5)))
    n_perms = float(len(perms5))  # 120.0
    n_pairs = 20.0  # 5 * 4

    funcs = {k: np.zeros(num_H) for k in ["x", "y1", "y2", "q", "j", "b", "m", "eS", "eY2"]}

    F3 = enum_3col_graphs(3)
    f3_map = {canon_3col_unlabeled(A, c): i for i, (A, c) in enumerate(F3)}
    nF3 = len(F3)  # 46

    F4 = enum_3col_graphs(4)
    f4_map = {canon_3col_unlabeled(A, c): i for i, (A, c) in enumerate(F4)}
    nF4 = len(F4)  # 222

    F3_1r = [enum_3col_flags([[0]], [c], 3) for c in (0, 1, 2)]
    f3_1r_map = [{canon_3col_flag(A, col, 1): i for i, (A, col) in enumerate(F3_1r[c])} for c in (0, 1, 2)]
    nF3_1r = [len(F3_1r[c]) for c in (0, 1, 2)]

    F4_1r = [enum_3col_flags([[0]], [c], 4) for c in (0, 1, 2)]
    f4_1r_map = [{canon_3col_flag(A, col, 1): i for i, (A, col) in enumerate(F4_1r[c])} for c in (0, 1, 2)]
    nF4_1r = [len(F4_1r[c]) for c in (0, 1, 2)]

    F4_2r = {euv: enum_3col_flags([[0, euv], [euv, 0]], [1, 2], 4) for euv in (0, 1)}
    f4_2r_map = {euv: {canon_3col_flag(A, col, 2): i for i, (A, col) in enumerate(F4_2r[euv])} for euv in (0, 1)}
    nF4_2r = {euv: len(F4_2r[euv]) for euv in (0, 1)}

    print(f"Flag counts: nF3={nF3}, nF4={nF4}, nF3_1r={nF3_1r}, nF4_1r={nF4_1r}, nF4_2r={nF4_2r}", flush=True)

    # Equalities: (p(S) - p(Y2)) * F4 = 0
    eq_half = np.zeros((nF4, num_H))

    # Max-Cut
    mc_local = [np.zeros((nF4_1r[c], num_H)) for c in (0, 1, 2)]
    mc_glob_nb = [np.zeros((nF3_1r[c], num_H)) for c in (0, 1, 2)]
    mc_one_sw = [[np.zeros((nF3_1r[c], num_H)) for _ in (0, 1)] for c in (0, 1, 2)]
    mc_edge_sw = {}
    for cu in (0, 1, 2):
        for cv in (0, 1, 2):
            for t in (0, 1):
                for cz in (0, 1, 2):
                    for euz in (0, 1):
                        for evz in (0, 1):
                            if euz and evz:
                                continue
                            mc_edge_sw[(cu, cv, t, cz, euz, evz)] = np.zeros(num_H)

    # Max-degree: (1/2 - d(v)) * F4_1r >= 0
    max_deg = [np.zeros((nF4_1r[c], num_H)) for c in (0, 1, 2)]

    # Model A swaps: (d_S(v) - d_S(u)) * F4_2r >= 0, plus rand_Y_A * F1
    swap_A = {euv: np.zeros((nF4_2r[euv], num_H)) for euv in (0, 1)}
    rand_Y_A = np.zeros((3, num_H))

    # Sparse-half rules
    f_eS = np.zeros((nF3, num_H))
    g_eS = np.zeros((nF3, num_H))
    f_eY2 = np.zeros((nF3, num_H))
    g_eY2 = np.zeros((nF3, num_H))
    f_yhalf = np.zeros((nF3, num_H))
    g_yhalf = np.zeros((nF3, num_H))
    f_m4 = np.zeros((nF3, num_H))
    g_m4 = np.zeros((nF3, num_H))

    f_A2 = [np.zeros((nF3_1r[c], num_H)) for c in (0, 1, 2)]
    g_A2 = [np.zeros((nF3_1r[c], num_H)) for c in (0, 1, 2)]

    # Rule A (exact degree 5): per root color c in {0, 1, 2}
    f_A = np.zeros((3, num_H))
    g_A = np.zeros((3, num_H))

    # W3(w0, w1) 3-part half family
    grid = [0.0, 0.25, 0.5, 0.75, 1.0]
    w_pairs = [(w0, w1) for w0 in grid for w1 in grid]
    f_w = {wp: np.zeros(num_H) for wp in w_pairs}
    g_w = {wp: np.ones(num_H) for wp in w_pairs}

    for h_idx, (HA, Hc) in enumerate(graphs):
        funcs["x"][h_idx] = sum(1 for c in Hc if c == 0) / 5.0
        funcs["y1"][h_idx] = sum(1 for c in Hc if c == 1) / 5.0
        funcs["y2"][h_idx] = sum(1 for c in Hc if c == 2) / 5.0

        q_c = j_c = b_c = eS_c = eY2_c = 0
        for i in range(5):
            si = 0 if Hc[i] == 0 else 1
            for j in range(5):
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

        # Half-size equalities
        for v in range(5):
            rem = [w for w in range(5) if w != v]
            FA = [[HA[u][w] for w in rem] for u in rem]
            Fc = [Hc[u] for u in rem]
            fi = f4_map[canon_3col_unlabeled(FA, Fc)]
            eq_half[fi, h_idx] += (1.0 if Hc[v] in (0, 1) else -1.0) / 5.0

        # Precompute subset caches for this graph H
        f3_u_cache = {}
        for comb in itertools.combinations(range(5), 3):
            FA = [[HA[a][b] for b in comb] for a in comb]
            Fc = [Hc[a] for a in comb]
            f3_u_cache[comb] = f3_map[canon_3col_unlabeled(FA, Fc)]

        f3_1r_cache = {}
        for v in range(5):
            vc = Hc[v]
            rem = [w for w in range(5) if w != v]
            for comb in itertools.combinations(rem, 2):
                verts = [v, comb[0], comb[1]]
                FA = [[HA[a][b] for b in verts] for a in verts]
                Fc = [Hc[a] for a in verts]
                f3_1r_cache[(v, comb)] = f3_1r_map[vc][canon_3col_flag(FA, Fc, 1)]

        f4_1r_cache = {}
        for v in range(5):
            vc = Hc[v]
            rem = [w for w in range(5) if w != v]
            for comb in itertools.combinations(rem, 3):
                verts = [v, comb[0], comb[1], comb[2]]
                FA = [[HA[a][b] for b in verts] for a in verts]
                Fc = [Hc[a] for a in verts]
                f4_1r_cache[(v, comb)] = f4_1r_map[vc][canon_3col_flag(FA, Fc, 1)]

        f4_2r_cache = {}
        for u in range(5):
            if Hc[u] != 1:
                continue
            for v in range(5):
                if v == u or Hc[v] != 2:
                    continue
                euv = HA[u][v]
                rem = [w for w in range(5) if w != u and w != v]
                for comb in itertools.combinations(rem, 2):
                    verts = [u, v, comb[0], comb[1]]
                    FA = [[HA[a][b] for b in verts] for a in verts]
                    Fc = [Hc[a] for a in verts]
                    f4_2r_cache[(u, v, comb)] = f4_2r_map[euv][canon_3col_flag(FA, Fc, 2)]

        sides = [0 if c == 0 else 1 for c in Hc]

        for p0, p1, p2, p3, p4 in perms5:
            vc = Hc[p0]
            # Sort remaining tuples for cache lookup
            c234 = tuple(sorted((p2, p3, p4)))
            c12 = (p1, p2) if p1 < p2 else (p2, p1)
            c34 = (p3, p4) if p3 < p4 else (p4, p3)

            # 1. Local MC flip & max-deg: v=p0, u=p1, flag=(p0; p2, p3, p4)
            fi4 = f4_1r_cache[(p0, c234)]
            if HA[p0][p1]:
                sgn = 1.0 if sides[p0] != sides[p1] else -1.0
                mc_local[vc][fi4, h_idx] += sgn / n_perms
            max_deg[vc][fi4, h_idx] += (0.5 - HA[p0][p1]) / n_perms

            # 2. Global nb cut, one-sided switch, Rule A2: v=p0, flag=(p0; p1, p2), edge=(p3, p4)
            fi3 = f3_1r_cache[(p0, c12)]
            if HA[p3][p4]:
                orig_cut = 1 if sides[p3] != sides[p4] else 0
                nb_cut = 1 if HA[p0][p3] != HA[p0][p4] else 0
                mc_glob_nb[vc][fi3, h_idx] += 0.5 * (orig_cut - nb_cut) / n_perms
                for t in (0, 1):
                    s3 = t if HA[p0][p3] else sides[p3]
                    s4 = t if HA[p0][p4] else sides[p4]
                    sw_cut = 1 if s3 != s4 else 0
                    mc_one_sw[vc][t][fi3, h_idx] += 0.5 * (orig_cut - sw_cut) / n_perms
                if not HA[p0][p3] and not HA[p0][p4]:
                    f_A2[vc][fi3, h_idx] += 0.5 / n_perms
            if not HA[p0][p3] and not HA[p0][p4]:
                g_A2[vc][fi3, h_idx] += 4.0 / n_perms

            # 3. Rule A: v=p0, aux=(p1, p2), edge=(p3, p4)
            # (1 - d(v))*(1/2 - d(v))*e(N(v), Nbar(v)) + (1/2 - d(v))^2*e(Nbar(v)) - c*(1 - d(v))^2 >= 0
            a1 = 1.0 - HA[p0][p1]
            a2 = 1.0 - HA[p0][p2]
            b1 = 0.5 - HA[p0][p1]
            b2 = 0.5 - HA[p0][p2]
            g_A[vc, h_idx] += (a1 * a2) / n_perms
            if HA[p3][p4]:
                if HA[p0][p3] != HA[p0][p4]:
                    f_A[vc, h_idx] += (0.5 * a1 * b2) / n_perms
                elif not HA[p0][p3] and not HA[p0][p4]:
                    f_A[vc, h_idx] += (0.5 * b1 * b2) / n_perms

            # 4. Edge-neighborhood switch: edge=(p0, p1), z=p2, test=(p3, p4)
            if HA[p0][p1] and HA[p3][p4]:
                orig_cut = 1 if sides[p3] != sides[p4] else 0
                cu, cv, cz = Hc[p0], Hc[p1], Hc[p2]
                euz, evz = HA[p0][p2], HA[p1][p2]
                for t in (0, 1):
                    s3 = t if HA[p0][p3] else ((1 - t) if HA[p1][p3] else sides[p3])
                    s4 = t if HA[p0][p4] else ((1 - t) if HA[p1][p4] else sides[p4])
                    sw_cut = 1 if s3 != s4 else 0
                    mc_edge_sw[(cu, cv, t, cz, euz, evz)][h_idx] += 0.5 * (orig_cut - sw_cut) / n_perms

            # 5. Model A pairwise swap: u=p0 (1), v=p1 (2), w=p2, flag=(p0, p1; p3, p4)
            if Hc[p0] == 1 and Hc[p1] == 2:
                diff = HA[p1][p2] - HA[p0][p2]
                if diff != 0 and Hc[p2] in (0, 1):
                    euv = HA[p0][p1]
                    fi2r = f4_2r_cache[(p0, p1, c34)]
                    swap_A[euv][fi2r, h_idx] += diff / n_perms

            # 6. rand_Y_A * F1: w1=p0, w2=p1, edge=(p2, p3), z=p4
            if HA[p2][p3]:
                in_y_0 = 1 if Hc[p0] in (1, 2) else 0
                in_y_1 = 1 if Hc[p1] in (1, 2) else 0
                in_y1_0 = 1 if Hc[p0] == 1 else 0
                in_y1_1 = 1 if Hc[p1] == 1 else 0
                is_b = 1 if sides[p2] != sides[p3] else 0
                is_j = 1 if (sides[p2] == 1 and sides[p3] == 1) else 0
                is_e01_11 = 1 if (Hc[p2] in (0, 1) and Hc[p3] in (0, 1) and not (Hc[p2] == 0 and Hc[p3] == 0)) else 0
                val_ry = 0.5 * (in_y_0 * in_y1_1 * is_b + in_y1_0 * in_y1_1 * is_j - in_y_0 * in_y_1 * is_e01_11)
                rand_Y_A[Hc[p4], h_idx] += val_ry / n_perms

            # 7. Lifted sparse-half rules: edge=(p0, p1), F3=(p2, p3, p4)
            fi_u3 = f3_u_cache[c234]
            g_eS[fi_u3, h_idx] += 1.0 / n_perms
            g_eY2[fi_u3, h_idx] += 1.0 / n_perms
            g_m4[fi_u3, h_idx] += 1.0 / n_perms
            in_y0 = 1 if Hc[p0] in (1, 2) else 0
            in_y1 = 1 if Hc[p1] in (1, 2) else 0
            if in_y0 and in_y1:
                g_yhalf[fi_u3, h_idx] += 4.0 / n_perms
                if HA[p0][p1]:
                    f_yhalf[fi_u3, h_idx] += 0.5 / n_perms
            if HA[p0][p1]:
                f_m4[fi_u3, h_idx] += (0.5 * 0.25) / n_perms
                if Hc[p0] in (0, 1) and Hc[p1] in (0, 1):
                    f_eS[fi_u3, h_idx] += 0.5 / n_perms
                if Hc[p0] == 2 and Hc[p1] == 2:
                    f_eY2[fi_u3, h_idx] += 0.5 / n_perms

            # 8. W3(w0, w1) 3-part half family: edge=(p0, p1), aux=(p2, p3)
            if HA[p0][p1]:
                c0, c1, c2, c3 = Hc[p0], Hc[p1], Hc[p2], Hc[p3]
                for w0, w1 in w_pairs:
                    w2_p2 = 2.0 * ((1.0 - w0) * (1 if c2 == 0 else 0) + (1.0 - w1) * (1 if c2 == 1 else 0))
                    w2_p3 = 2.0 * ((1.0 - w0) * (1 if c3 == 0 else 0) + (1.0 - w1) * (1 if c3 == 1 else 0))
                    wt0 = w0 if c0 == 0 else (w1 if c0 == 1 else w2_p2)
                    wt1 = w0 if c1 == 0 else (w1 if c1 == 1 else w2_p3)
                    f_w[(w0, w1)][h_idx] += (0.5 * wt0 * wt1) / n_perms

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
    SwapA_mat = deduplicate_rows(np.vstack([swap_A[0], swap_A[1], rand_Y_A]))

    sh_rules = []
    for i in range(nF3):
        sh_rules.append((f"eS_F3_{i}", f_eS[i], g_eS[i]))
        sh_rules.append((f"eY2_F3_{i}", f_eY2[i], g_eY2[i]))
        sh_rules.append((f"Yhalf_F3_{i}", f_yhalf[i], g_yhalf[i]))
        sh_rules.append((f"m4_F3_{i}", f_m4[i], g_m4[i]))
    for c in (0, 1, 2):
        sh_rules.append((f"RuleA_c{c}", f_A[c], g_A[c]))
        for i in range(nF3_1r[c]):
            sh_rules.append((f"A2_c{c}_{i}", f_A2[c][i], g_A2[c][i]))
    for wp in w_pairs:
        sh_rules.append((f"W3_{wp[0]:.2f}_{wp[1]:.2f}", f_w[wp], g_w[wp]))

    res = {
        "funcs": funcs,
        "eq_half": eq_half,
        "MC_mat": MC_mat,
        "MaxDeg_mat": MaxDeg_mat,
        "SwapA_mat": SwapA_mat,
        "sh_rules": sh_rules,
    }
    print(f"Computed N=5 constraints in {time.time()-t0:.2f}s: "
          f"eq_half={eq_half.shape[0]}, MC={MC_mat.shape[0]}, MaxDeg={MaxDeg_mat.shape[0]}, "
          f"SwapA={SwapA_mat.shape[0]}, SH_rules={len(sh_rules)}", flush=True)
    os.makedirs(os.path.dirname(CONS_CACHE_N5), exist_ok=True)
    tmp_path = f"{CONS_CACHE_N5}.{os.getpid()}.tmp"
    with open(tmp_path, "wb") as f:
        pickle.dump(res, f, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(tmp_path, CONS_CACHE_N5)
    return res


def verify_n5_on_c5(data, cons_dict):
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
    p_c5 = blowup_density_vector(5, data["graphs"], adj_c5, col_c5, wt_c5)
    f = cons_dict["funcs"]
    print("\n--- C5 Blowup N=5 Sanity Verification ---")
    print(f"  x={f['x']@p_c5:.6f}, y1={f['y1']@p_c5:.6f}, y2={f['y2']@p_c5:.6f}, "
          f"q={f['q']@p_c5:.6f}, j={f['j']@p_c5:.6f}, b={f['b']@p_c5:.6f}, m={f['m']@p_c5:.6f}")
    print(f"  eS={f['eS']@p_c5:.6f} (expect 0.02), eY2={f['eY2']@p_c5:.6f} (expect 0.02)")
    print(f"  max|eq_half @ p_c5| = {np.max(np.abs(cons_dict['eq_half'] @ p_c5)):.3e}")
    print(f"  min(MC @ p_c5)      = {np.min(cons_dict['MC_mat'] @ p_c5):.3e}")
    print(f"  min(MaxDeg @ p_c5)  = {np.min(cons_dict['MaxDeg_mat'] @ p_c5):.3e}")
    print(f"  min(SwapA @ p_c5)   = {np.min(cons_dict['SwapA_mat'] @ p_c5):.3e}")
    min_sh = min((fv @ p_c5) - 0.02 * (gv @ p_c5) for _, fv, gv in cons_dict["sh_rules"])
    print(f"  min(SH_rule(c=0.02) @ p_c5) = {min_sh:.3e}")
    if not (np.max(np.abs(cons_dict["eq_half"] @ p_c5)) < 1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["MC_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["MaxDeg_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (np.min(cons_dict["SwapA_mat"] @ p_c5) > -1e-12): raise AssertionError('Assertion failed')
    if not (min_sh > -1e-12): raise AssertionError('Assertion failed')
    print("  ALL N=5 C5 CHECKS PASSED!\n", flush=True)


def solve_beta_n5(label, num_H, blocks, cons_dict, bcl_budget=None, m_min=None, m_max=None,
                  lo=0.020, hi=0.029, steps=11):
    print(f"\n=== {label} ===", flush=True)
    funcs = cons_dict["funcs"]
    F_mat = np.vstack([f for _, f, _ in cons_dict["sh_rules"]])
    G_mat = np.vstack([g for _, _, g in cons_dict["sh_rules"]])

    # Reduce eq_half to linearly independent rows via QR/SVD for numerical cleanliness
    U, svals, Vt = np.linalg.svd(cons_dict["eq_half"], full_matrices=False)
    rank = int(np.sum(svals > 1e-10))
    eq_red = Vt[:rank]

    def check_c(c):
        t0 = time.time()
        p = cp.Variable(num_H, nonneg=True)
        s = cp.Variable()
        cons = [
            cp.sum(p) == 1.0,
            eq_red @ p == 0.0,
            cons_dict["MC_mat"] @ p >= 0.0,
            cons_dict["MaxDeg_mat"] @ p >= 0.0,
            cons_dict["SwapA_mat"] @ p >= 0.0,
            (F_mat - c * G_mat) @ p >= s,
        ]
        if bcl_budget is not None:
            cons.append((funcs["q"] + funcs["j"]) @ p <= bcl_budget)
        if m_min is not None:
            cons.append(funcs["m"] @ p >= m_min)
        if m_max is not None:
            cons.append(funcs["m"] @ p <= m_max)
        for kb, M_csc in blocks:
            cons.append(cp.reshape(M_csc @ p, (kb, kb), order="C") >> 0)
        prob = cp.Problem(cp.Maximize(s), cons)
        prob.solve(solver=cp.CLARABEL, verbose=False, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8)
        dt = time.time() - t0
        if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
            print(f"  c={c:.6f}: status={prob.status} ({dt:.1f}s)", flush=True)
            return -1.0, None
        pv = p.value
        sv = float(s.value)
        print(f"  c={c:.6f}: s={sv:+.3e} (m={funcs['m']@pv:.5f}, x={funcs['x']@pv:.5f}, "
              f"y1={funcs['y1']@pv:.5f}, q+j={(funcs['q']+funcs['j'])@pv:.5f}, "
              f"eS={funcs['eS']@pv:.5f}, {prob.status}, {dt:.1f}s)", flush=True)
        return sv, pv

    t_all = time.time()
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        sv, _ = check_c(mid)
        if sv >= -1e-7:
            lo = mid
        else:
            hi = mid
    print(f"-> RESULT [{label}]: beta(G) <= [{lo:.6f}, {hi:.6f}] (total {time.time()-t_all:.1f}s)", flush=True)
    return lo, hi


def main():
    data = build_3col_flag_algebra(5)
    cons = compute_3col_n5_constraints(data["graphs"], force_rebuild=True)
    verify_n5_on_c5(data, cons)
    blocks = build_psd_blocks(data)
    print(f"Built {len(blocks)} Aut(sigma)-reduced N=5 PSD blocks "
          f"(max dim={max(kb for kb, _ in blocks)}, total PSD entries={sum(kb*(kb+1)//2 for kb,_ in blocks)})",
          flush=True)
    num_H = len(data["graphs"])

    solve_beta_n5("1. 3-Col N=5 | ZERO EXTERNAL INPUTS", num_H, blocks, cons, lo=0.022, hi=0.029, steps=10)
    solve_beta_n5("2. 3-Col N=5 | BCL GENERAL (q+j<=2/47, m<=0.15985)", num_H, blocks, cons,
                  bcl_budget=2.0/47.0, m_max=3197.0/20000.0, lo=0.020, hi=0.027, steps=10)
    solve_beta_n5("3. 3-Col N=5 | BCL DENSE   (q+j<=1/25, m>=0.15985)", num_H, blocks, cons,
                  bcl_budget=1.0/25.0, m_min=3197.0/20000.0, lo=0.020, hi=0.027, steps=10)


if __name__ == "__main__":
    main()
