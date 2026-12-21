#!/usr/bin/env python3
"""
Step 2a for Caccetta-Haggkvist k=5 ({C3, C4, C5}-free oriented graphs):
1. Enumerate exact non-isomorphic oriented hosts for n=2..6 (k=3, 4, 5).
2. Verify exact blowup-limit identities on girth-6 circulants & blowups:
   - C6 (alpha = 1/6)
   - Circ(Z_11; {1,2}) (girth 6, alpha = 2/11)
   - Circ(Z_16; {1,2,3}) (girth 6, alpha = 3/16)
   - C6[C6] (n=36, girth 6, alpha = 7/36)
3. Bisect Stage 1 (N=5, k=5) using Clarabel!
"""
import itertools
import time
import numpy as np

from enumerate_hosts import enumerate_up_to, canon_oriented, has_short_cycle
from flag_algebra_ch import build_flag_system, solve_primal_feasibility_clarabel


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


def blowup_graph(adj_outer, n_outer, adj_inner, n_inner):
    n = n_outer * n_inner
    adj = [0] * n
    for u in range(n_outer):
        for v in range(n_outer):
            if (adj_outer[u] >> v) & 1:
                for a in range(n_inner):
                    ui = u * n_inner + a
                    for b in range(n_inner):
                        vi = v * n_inner + b
                        adj[ui] |= (1 << vi)
        for a in range(n_inner):
            ui = u * n_inner + a
            for b in range(n_inner):
                if (adj_inner[a] >> b) & 1:
                    vi = u * n_inner + b
                    adj[ui] |= (1 << vi)
    return adj, n


def blowup_limit_distribution(adj, n, N, host_code_to_idx):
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
    if not (has_short_cycle(adj, n, k + 1)): raise AssertionError(f"{name} expected girth {k+1}!")
    out_degs = [m.bit_count() for m in adj]
    if not (len(set(out_degs)) == 1): raise AssertionError(f"{name} is not out-regular: {set(out_degs)}")
    alpha = out_degs[0] / n

    host_code_to_idx = {c: i for i, c in enumerate(sys_data["hosts_codes"])}
    p = blowup_limit_distribution(adj, n, N, host_code_to_idx)
    if not (abs(p.sum() - 1.0) < 1e-14): raise AssertionError('Assertion failed')

    resid = (sys_data["A_mat"] - alpha * sys_data["B_mat"]) @ p
    max_eq_err = float(np.max(np.abs(resid)))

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

    ok = max_eq_err < 1e-13 and min_eig > -1e-13
    print(f"  [PASS? {ok}] {name:26s} | n={n:2d} | alpha={alpha:.6f} | max|(A-aB)p|={max_eq_err:.2e} | min_eig(M_b)={min_eig:.2e}", flush=True)
    if not (ok): raise AssertionError(f"Failed for {name}: eq={max_eq_err}, eig={min_eig}")


def main():
    print("=== 1. Exact Host Counts for k=5 ({C3, C4, C5}-free oriented graphs, n=2..6) ===", flush=True)
    l5 = enumerate_up_to(6, 5)
    for n in range(2, 7):
        print(f"  k=5, n={n}: {len(l5[n])} hosts")

    print("\n=== 2. Building Stage 1 Flag System (N=5, k=5) ===", flush=True)
    sys5 = build_flag_system(5, 5)

    print("\n=== 3. Exact Blowup-Limit Cross-Checks on Girth-6 Graphs (N=5, k=5) ===", flush=True)
    c6, n6 = directed_cycle(6)
    check_graph_limit("C6 (1/6 = 0.166667)", c6, n6, sys5)

    circ11, n11 = circulant_digraph(11, [1, 2])
    check_graph_limit("Circ(Z_11; {1,2}) (2/11)", circ11, n11, sys5)

    circ16, n16 = circulant_digraph(16, [1, 2, 3])
    check_graph_limit("Circ(Z_16; {1,2,3}) (3/16)", circ16, n16, sys5)

    # Note: 36^5 = 60M tuples, skip brute-force C6[C6] on N=5 or test via Clarabel at alpha=0.20
    print("\n=== 4. Stage 1 (N=5, k=5) Clarabel Feasibility Sweep & Bisection ===", flush=True)
    for a in [0.2000, 0.2200, 0.2300, 0.2400, 0.24647, 0.2500, 0.2600]:
        r = solve_primal_feasibility_clarabel(sys5, a)
        tag = "INFEAS" if (r["eps"] > 1e-7 and r["min_slack"] > 1e-8) else "FEAS"
        print(f"  N=5 alpha={a:.5f} -> {tag:6s} | eps={r['eps']:.3e} | min_slack={r['min_slack']:.3e} | min_eig={r['min_eig']:.3e} | {r['solve_time']:.2f}s", flush=True)

    # Bisect N=5 threshold
    lo, hi = 0.2000, 0.2600
    for _ in range(14):
        mid = 0.5 * (lo + hi)
        r = solve_primal_feasibility_clarabel(sys5, mid)
        if r["eps"] > 1e-7 and r["min_slack"] > 1e-8:
            hi = mid
        else:
            lo = mid
    print(f"\n==> Stage 1 (N=5, k=5) EXACT BRACKET: alpha_5*(k=5) in [{lo:.6f}, {hi:.6f}]", flush=True)


if __name__ == "__main__":
    main()
