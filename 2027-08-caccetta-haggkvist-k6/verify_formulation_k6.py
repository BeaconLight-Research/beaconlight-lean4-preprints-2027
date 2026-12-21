#!/usr/bin/env python3
"""
Step 2a for Caccetta-Haggkvist k=6 ({C3, C4, C5, C6}-free oriented graphs):
1. Enumerate exact non-isomorphic oriented hosts for n=2..6 (k=6).
2. Verify exact blowup-limit identities on girth-7 circulants:
   - C7 (alpha = 1/7)
   - Circ(Z_13; {1,2}) (girth 7, alpha = 2/13)
   - Circ(Z_19; {1,2,3}) (girth 7, alpha = 3/19)
3. Bisect Stage 1 (N=5, k=6) using Clarabel!
"""
import itertools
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
    print("=== 1. Exact Host Counts for k=6 ({C3, C4, C5, C6}-free oriented graphs, n=2..6) ===", flush=True)
    l6 = enumerate_up_to(6, 6)
    for n in range(2, 7):
        print(f"  k=6, n={n}: {len(l6[n])} hosts")

    print("\n=== 2. Building Stage 1 Flag System (N=5, k=6) ===", flush=True)
    sys5 = build_flag_system(5, 6)

    print("\n=== 3. Exact Blowup-Limit Cross-Checks on Girth-7 Graphs (N=5, k=6) ===", flush=True)
    c7, n7 = directed_cycle(7)
    check_graph_limit("C7 (1/7 = 0.142857)", c7, n7, sys5)

    circ13, n13 = circulant_digraph(13, [1, 2])
    check_graph_limit("Circ(Z_13; {1,2}) (2/13)", circ13, n13, sys5)

    circ19, n19 = circulant_digraph(19, [1, 2, 3])
    check_graph_limit("Circ(Z_19; {1,2,3}) (3/19)", circ19, n19, sys5)

    print("\n=== 4. Stage 1 (N=5, k=6) Clarabel Feasibility Sweep & Bisection ===", flush=True)
    for a in [0.16667, 0.1800, 0.1900, 0.2000, 0.2100, 0.21851, 0.2200]:
        r = solve_primal_feasibility_clarabel(sys5, a)
        tag = "INFEAS" if (r["eps"] > 1e-7 and r["min_slack"] > 1e-8) else "FEAS"
        print(f"  N=5 alpha={a:.5f} -> {tag:6s} | eps={r['eps']:.3e} | min_slack={r['min_slack']:.3e} | min_eig={r['min_eig']:.3e} | {r['solve_time']:.2f}s", flush=True)

    lo, hi = 0.16667, 0.2300
    for _ in range(14):
        mid = 0.5 * (lo + hi)
        r = solve_primal_feasibility_clarabel(sys5, mid)
        if r["eps"] > 1e-7 and r["min_slack"] > 1e-8:
            hi = mid
        else:
            lo = mid
    print(f"\n==> Stage 1 (N=5, k=6) EXACT BRACKET: alpha_5*(k=6) in [{lo:.6f}, {hi:.6f}]", flush=True)


if __name__ == "__main__":
    main()
