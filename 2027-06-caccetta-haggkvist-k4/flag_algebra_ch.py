#!/usr/bin/env python3
"""
Exact Flag Algebra SDP solver for the Caccetta-Haggkvist Conjecture (k=3 and k=4).
Supports N=5 (fast prototype) and N=6 (world-record strike).
"""
import itertools
import math
import time
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
try:
    import clarabel
except ImportError:
    clarabel = None

from enumerate_hosts import enumerate_up_to, decode_adj


def canon_flag(adj, n, t):
    """
    Canonical form of a t-labeled flag on n vertices:
    Vertices 0..t-1 are FIXED (labeled), vertices t..n-1 are unlabeled (can be permuted).
    Returns integer bitmask encoding canonical adjacency on n vertices.
    """
    if n - t <= 1:
        code = 0
        for i in range(n):
            code = (code << n) | adj[i]
        return code

    # Compute signature for unlabeled vertices u in t..n-1 based on relations to 0..t-1
    # plus out-degree / in-degree among unlabeled vertices
    unlab = list(range(t, n))
    in_mask = [0] * n
    for i in range(n):
        m = adj[i]
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            m ^= lsb
            in_mask[j] |= (1 << i)

    lab_mask = (1 << t) - 1
    unlab_mask = ((1 << n) - 1) ^ lab_mask

    colors = {}
    for u in unlab:
        # exact relation to each labeled vertex 0..t-1
        out_lab = adj[u] & lab_mask
        in_lab = in_mask[u] & lab_mask
        out_u = (adj[u] & unlab_mask).bit_count()
        in_u = (in_mask[u] & unlab_mask).bit_count()
        colors[u] = (out_lab, in_lab, out_u, in_u)

    # 1 round WL among unlabeled vertices if needed
    if len(set(colors.values())) < len(unlab):
        new_colors = {}
        for u in unlab:
            oc = sorted(colors[v] for v in unlab if (adj[u] >> v) & 1)
            ic = sorted(colors[v] for v in unlab if (in_mask[u] >> v) & 1)
            new_colors[u] = (colors[u], tuple(oc), tuple(ic))
        colors = new_colors

    groups = defaultdict(list)
    for u in unlab:
        groups[colors[u]].append(u)
    ordered_groups = [groups[c] for c in sorted(groups.keys())]

    best = None
    group_perms = [list(itertools.permutations(g)) for g in ordered_groups]
    fixed = list(range(t))
    for prod in itertools.product(*group_perms):
        perm = list(fixed)
        for p in prod:
            perm.extend(p)
        inv = [0] * n
        for idx, old_v in enumerate(perm):
            inv[old_v] = idx
        code = 0
        for new_i in range(n):
            old_i = perm[new_i]
            m = adj[old_i]
            row = 0
            while m:
                lsb = m & -m
                old_j = lsb.bit_length() - 1
                m ^= lsb
                row |= (1 << inv[old_j])
            code = (code << n) | row
        if best is None or code < best:
            best = code
    return best


def induced_sub_adj(adj, verts):
    """Return adjacency bitmask list for induced subgraph on ordered vertex list `verts`."""
    k = len(verts)
    sub = [0] * k
    for i, u in enumerate(verts):
        au = adj[u]
        row = 0
        for j, v in enumerate(verts):
            if (au >> v) & 1:
                row |= (1 << j)
        sub[i] = row
    return sub


def build_flag_system(N, max_forb_cycle, type_specs=None):
    """
    Build all exact integer tables for N-vertex flag algebra on oriented graphs
    forbidding directed cycles of length <= max_forb_cycle.

    type_specs: list of (t, m) pairs with 2m - t <= N.
    Returns dict containing hosts, out-regularity matrices (A, B), and PSD block data.
    """
    t_start = time.time()
    levels = enumerate_up_to(N, max_forb_cycle)
    hosts_codes = levels[N]
    hosts = [decode_adj(c, N) for c in hosts_codes]
    num_hosts = len(hosts)
    print(f"\nBuilding flag system: N={N}, k={max_forb_cycle}, |M_N|={num_hosts}")

    if type_specs is None:
        if N == 5:
            type_specs = [(0, 2), (1, 3), (2, 3), (3, 4)]
        elif N == 6:
            type_specs = [(0, 3), (1, 3), (2, 4), (3, 4), (4, 5)]
        else:
            raise ValueError(f"Unsupported N={N}")

    # 1. Build out-regularity linear constraints:
    # For each (N-1)-vertex 1-flag F, A[F, H] and B[F, H]
    t0 = time.time()
    flag1_map = {}
    A_entries = defaultdict(int)  # (f_idx, h_idx) -> int count
    B_entries = defaultdict(int)

    for h_idx, adj in enumerate(hosts):
        for v in range(N):
            for u in range(N):
                if u == v:
                    continue
                # 1-flag (H - u, root = v)
                verts = [v] + [w for w in range(N) if w != v and w != u]
                sub = induced_sub_adj(adj, verts)
                fc = canon_flag(sub, N - 1, 1)
                f_idx = flag1_map.get(fc)
                if f_idx is None:
                    f_idx = len(flag1_map)
                    flag1_map[fc] = f_idx
                B_entries[(f_idx, h_idx)] += 1
                if (adj[v] >> u) & 1:
                    A_entries[(f_idx, h_idx)] += 1

    num_eq = len(flag1_map)
    A_rows, A_cols, A_vals = [], [], []
    for (r, c), val in A_entries.items():
        A_rows.append(r); A_cols.append(c); A_vals.append(val)
    B_rows, B_cols, B_vals = [], [], []
    for (r, c), val in B_entries.items():
        B_rows.append(r); B_cols.append(c); B_vals.append(val)

    # Normalize by N*(N-1)
    denom_eq = N * (N - 1)
    A_mat = sp.csc_matrix((np.array(A_vals, dtype=np.float64) / denom_eq, (A_rows, A_cols)),
                          shape=(num_eq, num_hosts))
    B_mat = sp.csc_matrix((np.array(B_vals, dtype=np.float64) / denom_eq, (B_rows, B_cols)),
                          shape=(num_eq, num_hosts))
    print(f"  Out-regularity constraints: {num_eq} 1-flags on {N-1} verts ({time.time()-t0:.2f}s)")

    # 2. Build PSD blocks for each (t, m) in type_specs
    blocks = []
    for (t, m) in type_specs:
        t0 = time.time()
        s = m - t
        L = 2 * m - t
        if not (L <= N): raise AssertionError('Assertion failed')
        denom = math.factorial(N) // (math.factorial(s) * math.factorial(s) * math.factorial(N - L))

        # Types of size t: one representative per unlabeled t-vertex host!
        if t == 0:
            type_codes = [0]
            type_adjs = [[]]
        else:
            type_codes = levels[t]
            type_adjs = [decode_adj(c, t) for c in type_codes]

        # Map exact labeled t-tuple adjacency code -> type index
        # Wait: a labeled t-tuple in H can match type_idx ONLY if its exact labeled adj equals type_adjs[type_idx]
        # Note: we only need exact match to ONE canonical labeling of each type (all isomorphic labelings give identical PSD cones!)
        type_exact_code_to_idx = {}
        for idx, tadj in enumerate(type_adjs):
            code = 0
            for i in range(t):
                code = (code << t) | tadj[i]
            type_exact_code_to_idx[code] = idx

        # Per type: map flag canonical code -> local flag idx, and accumulate (h_idx, i, j) -> count
        flag_maps = [{} for _ in range(len(type_adjs))]
        # Store sparse entries per type: dict (h_idx, i, j) -> count with i <= j
        # Wait: let's store symmetric counts for i <= j:
        # For off-diagonal i < j, both (i,j) and (j,i) occur equally often, so we sum BOTH!
        # Let's store raw counts for (i, j) with i <= j where count[(h, i, j)] = total hits of (i,j) + (j,i) if i<j else hits of (i,i)
        # Wait: in Clarabel PSDConeTriangle (svec), off-diagonal entries are multiplied by sqrt(2)!
        # Let's keep raw entry D_{i,j} = hits(i,j) / denom (so D_{i,j} == D_{j,i}),
        # then <Q, D> = sum_i Q_{ii} D_{ii} + 2 * sum_{i<j} Q_{ij} D_{ij}
        #             = sum_i Q_{ii} D_{ii} + sum_{i<j} (sqrt(2) Q_{ij}) (sqrt(2) D_{ij})
        # So storing hits_single(i, j) = hits((i, j)) for i <= j is super clean!
        block_counts = [defaultdict(int) for _ in range(len(type_adjs))]

        # Precompute all ordered t-tuples of range(N)
        all_verts = tuple(range(N))
        t_tuples = list(itertools.permutations(all_verts, t)) if t > 0 else [()]

        # For each host H
        for h_idx, adj in enumerate(hosts):
            # Cache m-flag canonical codes for fixed theta? Yes!
            for theta in t_tuples:
                if t > 0:
                    # Check exact labeled adjacency of theta
                    tcode = 0
                    for a in theta:
                        au = adj[a]
                        row = 0
                        for j_idx, b in enumerate(theta):
                            if (au >> b) & 1:
                                row |= (1 << j_idx)
                        tcode = (tcode << t) | row
                    t_idx = type_exact_code_to_idx.get(tcode)
                    if t_idx is None:
                        continue
                else:
                    t_idx = 0

                rem = [v for v in all_verts if v not in theta]
                # Precompute flag idx for each s-subset S of rem
                s_subsets = list(itertools.combinations(rem, s))
                fmap = flag_maps[t_idx]
                sub_fidx = []
                for S in s_subsets:
                    verts = list(theta) + list(S)
                    sub = induced_sub_adj(adj, verts)
                    fc = canon_flag(sub, m, t)
                    fi = fmap.get(fc)
                    if fi is None:
                        fi = len(fmap)
                        fmap[fc] = fi
                    sub_fidx.append(fi)

                # Pairs of disjoint s-subsets
                bdict = block_counts[t_idx]
                num_sub = len(s_subsets)
                if L == N:
                    # Complement is unique! S_2 = rem \ S_1
                    # Index subsets by bitmask for O(1) complement lookup
                    rem_mask = 0
                    for v in rem:
                        rem_mask |= (1 << v)
                    mask_to_fi = {}
                    sub_masks = []
                    for S, fi in zip(s_subsets, sub_fidx):
                        sm = 0
                        for v in S:
                            sm |= (1 << v)
                        mask_to_fi[sm] = fi
                        sub_masks.append(sm)
                    for sm, fi1 in zip(sub_masks, sub_fidx):
                        fi2 = mask_to_fi[rem_mask ^ sm]
                        if fi1 <= fi2:
                            bdict[(h_idx, fi1, fi2)] += 1
                else:
                    sub_masks = []
                    for S in s_subsets:
                        sm = 0
                        for v in S:
                            sm |= (1 << v)
                        sub_masks.append(sm)
                    for a in range(num_sub):
                        ma = sub_masks[a]
                        fia = sub_fidx[a]
                        for b in range(num_sub):
                            if (ma & sub_masks[b]) == 0:
                                fib = sub_fidx[b]
                                if fia <= fib:
                                    bdict[(h_idx, fia, fib)] += 1

        # Store each non-empty type block
        total_flags = 0
        for t_idx in range(len(type_adjs)):
            d = len(flag_maps[t_idx])
            if d == 0:
                continue
            total_flags += d
            blocks.append({
                "t": t,
                "m": m,
                "type_idx": t_idx,
                "type_code": type_codes[t_idx],
                "dim": d,
                "denom": denom,
                "counts": block_counts[t_idx],  # (h_idx, i, j) -> int count (for i <= j; note if i < j, this counts ONLY ordered pairs with fi1=i, fi2=j, which equals hits(j,i))
            })
        print(f"  Type spec (t={t}, m={m}): {len(type_adjs)} types, total flags={total_flags}, denom={denom} ({time.time()-t0:.2f}s)")

    print(f"Flag system built in {time.time()-t_start:.2f}s total.")
    return {
        "N": N,
        "k": max_forb_cycle,
        "hosts_codes": hosts_codes,
        "hosts": hosts,
        "num_hosts": num_hosts,
        "num_eq": num_eq,
        "denom_eq": denom_eq,
        "A_mat": A_mat,
        "B_mat": B_mat,
        "A_entries": A_entries,
        "B_entries": B_entries,
        "blocks": blocks,
    }


def solve_primal_feasibility_clarabel(sys_data, alpha, verbose=False):
    """
    Solve the PRIMAL flag algebra feasibility problem at fixed alpha via Clarabel:
    Find p in R^{num_hosts}, eps >= 0 minimizing eps subject to:
      p >= 0
      sum(p) = 1
      -eps <= (A - alpha * B) p <= eps
      M_sigma(p) + eps * I >= 0  (PSD)

    In Clarabel standard conic form:
      min  0.5 x^T P x + q^T x
      s.t. A_c x + s = b_c,  s in K

    Decision vector x = [p (num_hosts), eps (1)].
    Objective: min eps  => q = [0, ..., 0, 1].
    Constraints (A_c x + s = b_c, s in K):
    1. ZeroCone (1): sum(p) = 1  => [1..1, 0] x + s = 1, s = 0
    2. NonnegativeCone (num_hosts): p >= 0 => [-I, 0] x + s = 0, s >= 0
    3. NonnegativeCone (1): eps >= 0 => [0, -1] x + s = 0, s >= 0
    4. NonnegativeCone (num_eq): (A - alpha B) p <= eps => [A - alpha B, -1] x + s = 0, s >= 0
    5. NonnegativeCone (num_eq): -(A - alpha B) p <= eps => [-(A - alpha B), -1] x + s = 0, s >= 0
    6. PSDConeTriangle for each block b (dim d, tri size d(d+1)/2):
       s = svec(M_b(p) + eps * I) in PSDConeTriangle(d)
       => A_block x + s = 0 with A_block = [-svec(D_b), -svec(I)]!
       Check: s = -A_block x = svec(M_b(p) + eps * I) >= 0!

    Note on Clarabel PSDConeTriangle ordering (column-major upper triangle!):
    For d x d symmetric matrix S, svec(S) has length d(d+1)/2:
    Column j = 0..d-1, row i = 0..j:
      idx(i, j) = j*(j+1)//2 + i
      value = S[i, j] if i == j else sqrt(2) * S[i, j].
    """
    num_hosts = sys_data["num_hosts"]
    num_eq = sys_data["num_eq"]
    blocks = sys_data["blocks"]
    n_vars = num_hosts + 1  # p[0..num_hosts-1], eps = x[num_hosts]

    # Build sparse constraint matrix A_c in chunks
    rows_list = []
    cols_list = []
    vals_list = []
    b_list = []
    cones = []
    row_offset = 0

    # 1. sum(p) = 1
    rows_list.append(np.full(num_hosts, row_offset, dtype=np.int64))
    cols_list.append(np.arange(num_hosts, dtype=np.int64))
    vals_list.append(np.ones(num_hosts, dtype=np.float64))
    b_list.append(np.array([1.0]))
    cones.append(clarabel.ZeroConeT(1))
    row_offset += 1

    # 2. p >= 0  =>  -p + s = 0
    rows_list.append(row_offset + np.arange(num_hosts, dtype=np.int64))
    cols_list.append(np.arange(num_hosts, dtype=np.int64))
    vals_list.append(-np.ones(num_hosts, dtype=np.float64))
    b_list.append(np.zeros(num_hosts))
    cones.append(clarabel.NonnegativeConeT(num_hosts))
    row_offset += num_hosts

    # 3. eps >= 0  =>  -eps + s = 0
    rows_list.append(np.array([row_offset], dtype=np.int64))
    cols_list.append(np.array([num_hosts], dtype=np.int64))
    vals_list.append(np.array([-1.0]))
    b_list.append(np.zeros(1))
    cones.append(clarabel.NonnegativeConeT(1))
    row_offset += 1

    # 4 & 5. -eps <= E p <= eps where E = A - alpha * B
    E = (sys_data["A_mat"] - alpha * sys_data["B_mat"]).tocoo()
    # 4: E p - eps + s = 0
    rows_list.append(row_offset + E.row.astype(np.int64))
    cols_list.append(E.col.astype(np.int64))
    vals_list.append(E.data.astype(np.float64))
    rows_list.append(row_offset + np.arange(num_eq, dtype=np.int64))
    cols_list.append(np.full(num_eq, num_hosts, dtype=np.int64))
    vals_list.append(-np.ones(num_eq, dtype=np.float64))
    b_list.append(np.zeros(num_eq))
    cones.append(clarabel.NonnegativeConeT(num_eq))
    row_offset += num_eq

    # 5: -E p - eps + s = 0
    rows_list.append(row_offset + E.row.astype(np.int64))
    cols_list.append(E.col.astype(np.int64))
    vals_list.append(-E.data.astype(np.float64))
    rows_list.append(row_offset + np.arange(num_eq, dtype=np.int64))
    cols_list.append(np.full(num_eq, num_hosts, dtype=np.int64))
    vals_list.append(-np.ones(num_eq, dtype=np.float64))
    b_list.append(np.zeros(num_eq))
    cones.append(clarabel.NonnegativeConeT(num_eq))
    row_offset += num_eq

    # 6. PSD blocks: -svec(M_b(p)) - eps * svec(I) + s = 0
    sqrt2 = math.sqrt(2.0)
    psd_offsets = []
    for blk in blocks:
        d = blk["dim"]
        tri = d * (d + 1) // 2
        denom = float(blk["denom"])
        psd_offsets.append((row_offset, d, tri))

        counts = blk["counts"]
        n_nnz = len(counts)
        r_arr = np.empty(n_nnz, dtype=np.int64)
        c_arr = np.empty(n_nnz, dtype=np.int64)
        v_arr = np.empty(n_nnz, dtype=np.float64)
        k_i = 0
        for (h_idx, i, j), cnt in counts.items():
            # i <= j guaranteed; column-major upper triangle index = j*(j+1)//2 + i
            tidx = (j * (j + 1)) // 2 + i
            r_arr[k_i] = row_offset + tidx
            c_arr[k_i] = h_idx
            # Note: D_{ij} = cnt / denom (for i==j) and for i<j, D_{ij} = cnt / denom too
            # because counts[(h,i,j)] counts ordered (S1,S2) with (fi1=i, fi2=j).
            # In svec, off-diagonal gets factor sqrt(2).
            val = cnt / denom
            if i != j:
                val *= sqrt2
            v_arr[k_i] = -val
            k_i += 1

        rows_list.append(r_arr)
        cols_list.append(c_arr)
        vals_list.append(v_arr)

        # -eps * svec(I) on diagonal entries (i == j -> tidx = i*(i+1)//2 + i)
        diag_idx = np.array([row_offset + (i * (i + 1)) // 2 + i for i in range(d)], dtype=np.int64)
        rows_list.append(diag_idx)
        cols_list.append(np.full(d, num_hosts, dtype=np.int64))
        vals_list.append(-np.ones(d, dtype=np.float64))

        b_list.append(np.zeros(tri))
        cones.append(clarabel.PSDTriangleConeT(d))
        row_offset += tri

    all_rows = np.concatenate(rows_list)
    all_cols = np.concatenate(cols_list)
    all_vals = np.concatenate(vals_list)
    A_c = sp.csc_matrix((all_vals, (all_rows, all_cols)), shape=(row_offset, n_vars))
    b_c = np.concatenate(b_list)
    P_c = sp.csc_matrix((n_vars, n_vars))
    q_c = np.zeros(n_vars, dtype=np.float64)
    q_c[num_hosts] = 1.0

    settings = clarabel.DefaultSettings()
    settings.verbose = verbose
    settings.tol_gap_abs = 1e-10
    settings.tol_gap_rel = 1e-10
    settings.tol_feas = 1e-10
    settings.max_iter = 200

    solver = clarabel.DefaultSolver(P_c, q_c, A_c, b_c, cones, settings)
    sol = solver.solve()

    x = np.asarray(sol.x, dtype=np.float64)
    z = np.asarray(sol.z, dtype=np.float64)
    eps = x[num_hosts]
    p = x[:num_hosts]

    # Extract dual certificate from z:
    # Dual of (min q^T x s.t. A_c x + s = b_c, s in K):
    #   max -b_c^T z  s.t.  A_c^T z + q = 0, z in K^*
    # Here b_c = [1, 0, ...], so dual obj = -z[0] (= eps at optimality).
    # Let's unpack z:
    #   z_0 = z[0] (free, dual of sum(p)=1)
    #   z_p = z[1 : 1+num_hosts] >= 0 (dual of p >= 0)
    #   z_eps = z[1+num_hosts] >= 0
    #   z_pos = z[2+num_hosts : 2+num_hosts+num_eq] >= 0 (dual of E p - eps <= 0)
    #   z_neg = z[2+num_hosts+num_eq : 2+num_hosts+2*num_eq] >= 0 (dual of -E p - eps <= 0)
    #   z_psd_b >= 0 in PSDConeTriangle
    # Check A_c^T z + q = 0 for p-coordinates:
    #   z_0 * 1 - z_p + E^T (z_pos - z_neg) - sum_b D_b^T z_psd_b = 0
    #   => E^T (z_pos - z_neg) - sum_b D_b^T z_psd_b = -z_0 * 1 + z_p >= (-z_0) * 1!
    # Since -z_0 = eps > 0 when infeasible, setting y = z_pos - z_neg and Q_b = smat(z_psd_b) >= 0:
    #   (E^T y)_H - sum_b <Q_b, D_b^(H)> >= eps > 0  for EVERY host H!!
    y_pos = z[2 + num_hosts : 2 + num_hosts + num_eq]
    y_neg = z[2 + num_hosts + num_eq : 2 + num_hosts + 2 * num_eq]
    y = y_pos - y_neg

    Q_list = []
    for (off, d, tri) in psd_offsets:
        zv = z[off : off + tri]
        Q = np.zeros((d, d), dtype=np.float64)
        for j in range(d):
            base = (j * (j + 1)) // 2
            for i in range(j):
                val = zv[base + i] / sqrt2
                Q[i, j] = val
                Q[j, i] = val
            Q[j, j] = zv[base + j]
        Q_list.append(Q)

    # Independent verification of dual certificate margin!
    lhs = (sys_data["A_mat"] - alpha * sys_data["B_mat"]).T @ y
    for blk, Q in zip(blocks, Q_list):
        denom = float(blk["denom"])
        for (h_idx, i, j), cnt in blk["counts"].items():
            if i == j:
                lhs[h_idx] -= (cnt / denom) * Q[i, j]
            else:
                lhs[h_idx] -= 2.0 * (cnt / denom) * Q[i, j]
    min_slack = float(np.min(lhs))
    min_eig = min(float(np.min(np.linalg.eigvalsh(Q))) for Q in Q_list)

    return {
        "status": str(sol.status),
        "eps": float(eps),
        "dual_obj": float(-z[0]),
        "min_slack": min_slack,
        "min_eig": min_eig,
        "p": p,
        "y": y,
        "Q_list": Q_list,
        "solve_time": sol.solve_time,
    }


def binary_search_alpha(sys_data, lo=0.20, hi=0.45, iters=18, tol=1e-7):
    print(f"\nBinary search for alpha* (N={sys_data['N']}, k={sys_data['k']}) in [{lo}, {hi}]:")
    for it in range(iters):
        mid = 0.5 * (lo + hi)
        res = solve_primal_feasibility_clarabel(sys_data, mid, verbose=False)
        feasible = (res["eps"] < tol)
        tag = "FEAS" if feasible else "INFEAS"
        print(f"  iter {it:2d}: alpha={mid:.7f} -> {tag:6s} | eps={res['eps']:.3e} | min_slack={res['min_slack']:.3e} | min_eig={res['min_eig']:.3e} | {res['solve_time']:.2f}s", flush=True)
        if feasible:
            lo = mid
        else:
            hi = mid
    print(f"==> Bracket: alpha* in [{lo:.7f}, {hi:.7f}]")
    return lo, hi


if __name__ == "__main__":
    print("============================================================")
    print("STAGE 1A: Sanity Check on k=3, N=5 (C3-free oriented graphs)")
    print("============================================================")
    sys_k3_n5 = build_flag_system(N=5, max_forb_cycle=3)
    binary_search_alpha(sys_k3_n5, lo=0.33, hi=0.38, iters=15)

    print("\n============================================================")
    print("STAGE 1B: Target k=4, N=5 ({C3, C4}-free oriented graphs)")
    print("============================================================")
    sys_k4_n5 = build_flag_system(N=5, max_forb_cycle=4)
    binary_search_alpha(sys_k4_n5, lo=0.25, hi=0.35, iters=15)
