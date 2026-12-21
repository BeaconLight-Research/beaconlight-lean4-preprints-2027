"""
Exact-integer 3-Colored Triangle-Free Flag Algebra Engine (N = 4, 5).
Colors:
  0 = X        (smaller side of Max-Cut, |X| <= 1/2)
  1 = Y_low    (subset of Y added to X to form half S = X U Y_low, |X| + |Y_low| = 1/2)
  2 = Y_high   (Y minus Y_low, |Y_high| = 1/2)
"""
import itertools
import os
import pickle
import time
import numpy as np


def canon_3col_unlabeled(A, cols):
    n = len(A)
    degs = [sum(row) for row in A]
    groups = {}
    for v in range(n):
        groups.setdefault((cols[v], degs[v]), []).append(v)
    sorted_groups = [groups[k] for k in sorted(groups.keys())]
    best = None
    for prod in itertools.product(*(itertools.permutations(g) for g in sorted_groups)):
        perm = [v for tup in prod for v in tup]
        cc = tuple(cols[p] for p in perm)
        code = []
        for i in range(n):
            pi = perm[i]
            row = A[pi]
            for j in range(i + 1, n):
                code.append(row[perm[j]])
        t = (cc, tuple(code))
        if best is None or t < best:
            best = t
    return best


def canon_3col_flag(A, cols, s):
    """Canonical form of a 3-colored sigma-flag on n vertices with 0..s-1 fixed."""
    n = len(A)
    u_verts = list(range(s, n))
    groups = {}
    for v in u_verts:
        sig = (cols[v], tuple(A[v][i] for i in range(s)), sum(A[v][j] for j in u_verts))
        groups.setdefault(sig, []).append(v)
    sorted_groups = [groups[k] for k in sorted(groups.keys())]
    fixed = list(range(s))
    best = None
    for prod in itertools.product(*(itertools.permutations(g) for g in sorted_groups)):
        perm = fixed + [v for tup in prod for v in tup]
        cc = tuple(cols[p] for p in perm)
        code = []
        for i in range(n):
            pi = perm[i]
            row = A[pi]
            for j in range(i + 1, n):
                code.append(row[perm[j]])
        t = (cc, tuple(code))
        if best is None or t < best:
            best = t
    return best


def enum_3col_graphs(n):
    """Enumerate all non-isomorphic 3-colored triangle-free graphs on n vertices."""
    if n == 0:
        return [([], [])]
    prev = enum_3col_graphs(n - 1)
    seen = set()
    res = []
    for A, cols in prev:
        for mask in range(1 << (n - 1)):
            nbrs = [i for i in range(n - 1) if (mask >> i) & 1]
            ok = True
            for i1 in range(len(nbrs)):
                u = nbrs[i1]
                for i2 in range(i1 + 1, len(nbrs)):
                    if A[u][nbrs[i2]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            B = [row + [0] for row in A] + [[0] * n]
            for u in nbrs:
                B[n - 1][u] = B[u][n - 1] = 1
            for c in (0, 1, 2):
                Bc = cols + [c]
                key = canon_3col_unlabeled(B, Bc)
                if key not in seen:
                    seen.add(key)
                    res.append((B, Bc))
    return res


def enum_3col_flags(sig_A, sig_c, m):
    """Enumerate all non-isomorphic 3-colored sigma-flags on m vertices extending (sig_A, sig_c)."""
    s = len(sig_A)
    if m == s:
        return [(sig_A, sig_c)]
    prev = enum_3col_flags(sig_A, sig_c, m - 1)
    seen = set()
    res = []
    for A, cols in prev:
        for mask in range(1 << (m - 1)):
            nbrs = [i for i in range(m - 1) if (mask >> i) & 1]
            ok = True
            for i1 in range(len(nbrs)):
                u = nbrs[i1]
                for i2 in range(i1 + 1, len(nbrs)):
                    if A[u][nbrs[i2]]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            B = [row + [0] for row in A] + [[0] * m]
            for u in nbrs:
                B[m - 1][u] = B[u][m - 1] = 1
            for c in (0, 1, 2):
                Bc = cols + [c]
                key = canon_3col_flag(B, Bc, s)
                if key not in seen:
                    seen.add(key)
                    res.append((B, Bc))
    return res


def find_aut_involution(sig_A, sig_c):
    """Find an order-2 automorphism of (sig_A, sig_c) if one exists."""
    s = len(sig_A)
    for perm in itertools.permutations(range(s)):
        if perm == tuple(range(s)):
            continue
        if any(perm[perm[i]] != i for i in range(s)):
            continue
        if any(sig_c[perm[i]] != sig_c[i] for i in range(s)):
            continue
        ok = True
        for i in range(s):
            for j in range(i + 1, s):
                if sig_A[perm[i]][perm[j]] != sig_A[i][j]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            return perm
    return None


def get_involution_basis(inv_perm):
    """Orthonormal basis (U_plus, U_minus) for +1/-1 eigenspaces of an involution."""
    k = len(inv_perm)
    plus_cols = []
    minus_cols = []
    seen = set()
    s2 = 1.0 / np.sqrt(2.0)
    for i in range(k):
        if i in seen:
            continue
        j = inv_perm[i]
        if i == j:
            v = np.zeros(k)
            v[i] = 1.0
            plus_cols.append(v)
            seen.add(i)
        else:
            vp = np.zeros(k)
            vp[i] = s2
            vp[j] = s2
            vm = np.zeros(k)
            vm[i] = s2
            vm[j] = -s2
            plus_cols.append(vp)
            minus_cols.append(vm)
            seen.add(i)
            seen.add(j)
    Up = np.column_stack(plus_cols) if plus_cols else np.zeros((k, 0))
    Um = np.column_stack(minus_cols) if minus_cols else np.zeros((k, 0))
    return Up, Um


def build_3col_flag_algebra(N, force_rebuild=False):
    cache_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".cache")
    os.makedirs(cache_dir, exist_ok=True)
    cache_path = os.path.join(cache_dir, f"3col_n{N}_flag_algebra.pkl")
    if not force_rebuild and os.path.exists(cache_path):
        t0 = time.time()
        with open(cache_path, "rb") as f:
            data = pickle.load(f)
        print(f"Loaded 3-col N={N} flag algebra cache in {time.time()-t0:.2f}s "
              f"(|F_{N}^(3)|={len(data['graphs'])}, {len(data['types'])} types)", flush=True)
        return data

    t0 = time.time()
    graphs = enum_3col_graphs(N)
    num_H = len(graphs)
    print(f"Enumerated |F_{N}^(3)| = {num_H} in {time.time()-t0:.2f}s", flush=True)

    # All (s, m) levels with 2m - s = N and s < m
    levels = []
    for s in range(N):
        if (N + s) % 2 == 0:
            m = (N + s) // 2
            if m > s:
                levels.append((s, m))

    types_data = []
    total_raw_entries = 0
    for s, m in levels:
        t_lvl = time.time()
        sigmas = enum_3col_graphs(s)
        d = m - s  # number of unlabeled vertices in each flag
        # Number of ordered embeddings of sigma in H: N! / (N-s)!
        # Number of ways to choose d vertices for F_a and remaining d for F_b: C(N-s, d)
        denom = 1
        for x in range(N - s + 1, N + 1):
            denom *= x
        # C(2d, d)
        comb = 1
        for i in range(1, d + 1):
            comb = comb * (d + i) // i
        denom *= comb

        # Precompute all combinations of d indices from range(2d)
        sub_d = list(itertools.combinations(range(2 * d), d))

        lvl_types = 0
        lvl_dims = []
        for sig_A, sig_c in sigmas:
            flags = enum_3col_flags(sig_A, sig_c, m)
            k = len(flags)
            f_map = {canon_3col_flag(FA, Fc, s): idx for idx, (FA, Fc) in enumerate(flags)}

            # Check for Aut(sigma) involution
            aut_perm = find_aut_involution(sig_A, sig_c)
            aut_flag_perm = None
            if aut_perm is not None:
                aut_flag_perm = []
                for FA, Fc in flags:
                    # Apply aut_perm to 0..s-1, keep s..m-1 fixed
                    full_p = list(aut_perm) + list(range(s, m))
                    PA = [[FA[full_p[i]][full_p[j]] for j in range(m)] for i in range(m)]
                    Pc = [Fc[full_p[i]] for i in range(m)]
                    aut_flag_perm.append(f_map[canon_3col_flag(PA, Pc, s)])

            # Build M_sparse[h_idx] = dict[(i, j)] -> exact integer count
            M_sparse = [{} for _ in range(num_H)]
            for h_idx, (HA, Hc) in enumerate(graphs):
                d_counts = M_sparse[h_idx]
                # Find all ordered embeddings of (sig_A, sig_c) in (HA, Hc)
                if s == 0:
                    embs = [()]
                else:
                    # Filter vertices by color first
                    cand_by_c = [[v for v in range(N) if Hc[v] == c] for c in (0, 1, 2)]
                    # Recursive embedding
                    embs = []
                    def bt(pos, cur, used):
                        if pos == s:
                            embs.append(tuple(cur))
                            return
                        sc = sig_c[pos]
                        for v in cand_by_c[sc]:
                            if v in used:
                                continue
                            ok = True
                            for prev_i in range(pos):
                                if HA[v][cur[prev_i]] != sig_A[pos][prev_i]:
                                    ok = False
                                    break
                            if ok:
                                cur.append(v)
                                used.add(v)
                                bt(pos + 1, cur, used)
                                used.remove(v)
                                cur.pop()
                    bt(0, [], set())

                if not embs:
                    continue

                for emb in embs:
                    emb_set = set(emb)
                    rem = [v for v in range(N) if v not in emb_set]
                    # Cache flag index for each d-subset of rem
                    sub_idx = {}
                    for comb_idx in sub_d:
                        verts = list(emb) + [rem[q] for q in comb_idx]
                        FA = [[HA[u][w] for w in verts] for u in verts]
                        Fc = [Hc[u] for u in verts]
                        sub_idx[comb_idx] = f_map[canon_3col_flag(FA, Fc, s)]
                    all_rem_idx = set(range(2 * d))
                    for comb_idx in sub_d:
                        ia = sub_idx[comb_idx]
                        comp = tuple(sorted(all_rem_idx - set(comb_idx)))
                        ib = sub_idx[comp]
                        key = (ia, ib)
                        d_counts[key] = d_counts.get(key, 0) + 1

            types_data.append({
                "s": s,
                "m": m,
                "sig_A": sig_A,
                "sig_c": sig_c,
                "k": k,
                "denom": denom,
                "aut_flag_perm": aut_flag_perm,
                "M_sparse": M_sparse,
            })
            lvl_types += 1
            lvl_dims.append(k)
            total_raw_entries += k * (k + 1) // 2

        print(f"  Level (s={s}, m={m}): {lvl_types} types, k in [{min(lvl_dims)}, {max(lvl_dims)}], "
              f"sum k(k+1)/2 = {sum(k*(k+1)//2 for k in lvl_dims)} ({time.time()-t_lvl:.2f}s)", flush=True)

    print(f"Total 3-col N={N}: {len(types_data)} types, {total_raw_entries} raw PSD entries ({time.time()-t0:.2f}s)", flush=True)
    data = {"N": N, "graphs": graphs, "types": types_data}
    tmp_path = f"{cache_path}.{os.getpid()}.tmp"
    with open(tmp_path, "wb") as f:
        pickle.dump(data, f, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(tmp_path, cache_path)
    return data


def blowup_density_vector(N, graphs, adj_parts, col_parts, weights):
    """
    Compute exact flag density vector p in Delta(F_N^(3)) for a weighted blowup
    with parts having adjacency adj_parts, colors col_parts, and vertex weights.
    """
    if not (abs(sum(weights) - 1.0) < 1e-12): raise AssertionError('Assertion failed')
    P = len(weights)
    g_map = {canon_3col_unlabeled(A, c): idx for idx, (A, c) in enumerate(graphs)}
    p = np.zeros(len(graphs))
    for tup in itertools.product(range(P), repeat=N):
        w = 1.0
        for v in tup:
            w *= weights[v]
        if w == 0.0:
            continue
        A = [[adj_parts[tup[i]][tup[j]] for j in range(N)] for i in range(N)]
        c = [col_parts[tup[i]] for i in range(N)]
        idx = g_map[canon_3col_unlabeled(A, c)]
        p[idx] += w
    return p


if __name__ == "__main__":
    data4 = build_3col_flag_algebra(4, force_rebuild=True)
    # Sanity test on C5 blowup!
    # Parts: 0 (X, 0.2), 1 (Y_high, 0.2), 2 (X, 0.2), 3a (Y_low, 0.1), 3b (Y_high, 0.1), 4 (Y_high, 0.2)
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
    p_c5 = blowup_density_vector(4, data4["graphs"], adj_c5, col_c5, wt_c5)
    print(f"C5 density sum = {p_c5.sum():.12f}")
    # Check PSDness of all blocks at p_c5!
    min_eig = 1e9
    for td in data4["types"]:
        k = td["k"]
        denom = float(td["denom"])
        M = np.zeros((k, k))
        for h_idx, d in enumerate(td["M_sparse"]):
            if p_c5[h_idx] == 0:
                continue
            for (i, j), cnt in d.items():
                M[i, j] += p_c5[h_idx] * (cnt / denom)
        eigs = np.linalg.eigvalsh(0.5 * (M + M.T))
        min_eig = min(min_eig, eigs[0])
    print(f"C5 min PSD eigenvalue across all N=4 blocks: {min_eig:.3e}")
