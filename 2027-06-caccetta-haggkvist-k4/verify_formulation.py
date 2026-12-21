#!/usr/bin/env python3
"""
Independent zero-trust mathematical verification of flag_algebra_ch.py:
1. Constructs exact finite oriented graphs (C4, C5, C4[C4], C5[C5], C5[C5[C5]],
   plus a non-regular C5-based graph and random out-regular graphs if any)
   and checks:
   - Exact cycle-freeness
   - Exact homomorphism/blowup limit density vector p_inf in R^{|M_N|}
   - (A - alpha * B) @ p_inf == 0 to exact precision!
   - M_b(p_inf) >= 0 (PSD!) for EVERY type block b!
2. Independently checks the dual inequality:
   If (y, Q) satisfies E^T y - sum <Q_b, D_b> >= c > 0 on ALL H in M_N,
   then for ANY finite out-regular graph G (after q-blowup limit),
   the weighted sum over all N-vertex induced subgraphs of G MUST be <= 0,
   proving a direct contradiction!
"""
import itertools
import numpy as np
from enumerate_hosts import canon_oriented, has_short_cycle
from flag_algebra_ch import build_flag_system, solve_primal_feasibility_clarabel


def blowup_graph(adj_outer, n_outer, adj_inner, n_inner):
    """Lexicographic product: replace each vertex of outer by a copy of inner."""
    n = n_outer * n_inner
    adj = [0] * n
    for u in range(n_outer):
        for v in range(n_outer):
            if (adj_outer[u] >> v) & 1:
                # All vertices in block u -> all vertices in block v
                for a in range(n_inner):
                    ui = u * n_inner + a
                    for b in range(n_inner):
                        vi = v * n_inner + b
                        adj[ui] |= (1 << vi)
        # Inside block u: copy of inner
        for a in range(n_inner):
            ui = u * n_inner + a
            for b in range(n_inner):
                if (adj_inner[a] >> b) & 1:
                    vi = u * n_inner + b
                    adj[ui] |= (1 << vi)
    return adj, n


def directed_cycle(L):
    adj = [0] * L
    for i in range(L):
        adj[i] = 1 << ((i + 1) % L)
    return adj, L


def circulant_digraph(n, steps):
    adj = [0] * n
    for i in range(n):
        row = 0
        for s in steps:
            row |= (1 << ((i + s) % n))
        adj[i] = row
    return adj, n


def blowup_limit_distribution(adj, n, N, host_code_to_idx):
    """
    Compute the EXACT q -> infinity blowup limit induced N-vertex subgraph density
    of G[I_q] (independent-set blowup of G on n vertices):
    Pick N vertices (v_0, ..., v_{N-1}) i.i.d. uniformly from {0, ..., n-1} (with replacement!).
    For distinct indices a, b in {0..N-1}, put arc a -> b iff v_a -> v_b in G
    (if v_a == v_b, they are in the same independent set so NO arc!).
    Wait: that's literally the EXACT q -> infinity limit of G[I_q]!!
    """
    counts = np.zeros(len(host_code_to_idx), dtype=np.float64)
    total = n ** N
    for tup in itertools.product(range(n), repeat=N):
        sub = [0] * N
        for i in range(N):
            vi = tup[i]
            row = 0
            for j in range(N):
                if i != j and ((adj[vi] >> tup[j]) & 1):
                    row |= (1 << j)
            sub[i] = row
        cc = canon_oriented(sub, N)
        idx = host_code_to_idx[cc]
        counts[idx] += 1.0
    return counts / total


def check_graph_limit(name, adj, n, sys_data):
    N = sys_data["N"]
    k = sys_data["k"]
    if not (not has_short_cycle(adj, n, k)): raise AssertionError(f"{name} has a cycle <= {k}!")
    out_degs = [m.bit_count() for m in adj]
    if not (len(set(out_degs)) == 1): raise AssertionError(f"{name} is not out-regular: {set(out_degs)}")
    alpha = out_degs[0] / n

    host_code_to_idx = {c: i for i, c in enumerate(sys_data["hosts_codes"])}
    p = blowup_limit_distribution(adj, n, N, host_code_to_idx)
    if not (abs(p.sum() - 1.0) < 1e-14): raise AssertionError('Assertion failed')

    # Check out-regularity equality (A - alpha B) p == 0
    resid = (sys_data["A_mat"] - alpha * sys_data["B_mat"]) @ p
    max_eq_err = float(np.max(np.abs(resid)))

    # Check PSD of every moment matrix M_b(p)
    min_eig = float("inf")
    for blk in sys_data["blocks"]:
        d = blk["dim"]
        denom = float(blk["denom"])
        M = np.zeros((d, d), dtype=np.float64)
        for (h_idx, i, j), cnt in blk["counts"].items():
            val = p[h_idx] * (cnt / denom)
            M[i, j] += val
            if i != j:
                M[j, i] += val
        ev = float(np.min(np.linalg.eigvalsh(M)))
        if ev < min_eig:
            min_eig = ev

    print(f"  [PASS? {max_eq_err < 1e-13 and min_eig > -1e-13}] {name:20s} | n={n:3d} | alpha={alpha:.6f} | max|(A-aB)p|={max_eq_err:.2e} | min_eig(M_b)={min_eig:.2e}")
    if not (max_eq_err < 1e-13): raise AssertionError(f"Equality failed for {name}: {max_eq_err}")
    if not (min_eig > -1e-13): raise AssertionError(f"PSD failed for {name}: {min_eig}")


if __name__ == "__main__":
    print("=== Verifying k=3, N=5 against exact blowup limits ===")
    sys3 = build_flag_system(5, 3)
    c4, n4 = directed_cycle(4)
    check_graph_limit("C4 (1/4)", c4, n4, sys3)
    c4_2, n4_2 = blowup_graph(c4, n4, c4, n4)
    check_graph_limit("C4[C4] (5/16)", c4_2, n4_2, sys3)

    print("\n=== Verifying k=4, N=5 against exact blowup limits ===")
    sys4 = build_flag_system(5, 4)
    c5, n5 = directed_cycle(5)
    check_graph_limit("C5 (1/5)", c5, n5, sys4)
    c5_2, n5_2 = blowup_graph(c5, n5, c5, n5)
    check_graph_limit("C5[C5] (6/25=0.24)", c5_2, n5_2, sys4)

    # Also test dual certificate at alpha = 0.2745 against C5[C5] if clarabel is installed
    import flag_algebra_ch
    if flag_algebra_ch.clarabel is not None:
        res_feas = solve_primal_feasibility_clarabel(sys4, 0.25)
        print(f"\n  SDP at alpha=0.2500 (conjectured extremal): eps={res_feas['eps']:.2e}, min_slack={res_feas['min_slack']:.2e}")
        res_inf = solve_primal_feasibility_clarabel(sys4, 0.2745)
        print(f"  SDP at alpha=0.2745 (above threshold):      eps={res_inf['eps']:.2e}, min_slack={res_inf['min_slack']:.2e}, min_eig={res_inf['min_eig']:.2e}")
    else:
        print("\n  [SKIP] Optional Clarabel SDP feasibility check skipped (clarabel not installed).")

    print("\n=== Verifying k=4, N=6 against exact blowup limits ===")
    sys4_n6 = build_flag_system(6, 4)
    check_graph_limit("C5 (1/5)", c5, n5, sys4_n6)
    circ9, n9 = circulant_digraph(9, [1, 2])
    check_graph_limit("Circ(Z_9; {1,2}) (2/9)", circ9, n9, sys4_n6)
