#!/usr/bin/env python3
"""
Exact enumerator for oriented graphs forbidding directed cycles of length <= k.
Cross-checks k=3 against known OEIS / Uyar count (6,583 for n=6) and enumerates k=4 ({C3, C4}-free).
"""
import itertools
import time
from collections import defaultdict


def has_short_cycle(adj_mask, n, max_len):
    """
    adj_mask: list of length n where bit j of adj_mask[i] is 1 iff i -> j.
    Returns True iff there is a directed cycle of length in [2, max_len].
    Note: oriented graphs already forbid length 2, checked here too if needed.
    """
    # Check using bitmask reachability from each start vertex u
    # Only need to check cycles whose minimum vertex is u.
    for u in range(n):
        # mask of vertices > u
        higher = ~((1 << (u + 1)) - 1) & ((1 << n) - 1)
        frontier = adj_mask[u] & higher
        if not frontier:
            continue
        for step in range(2, max_len + 1):
            # Check if any vertex in frontier has an edge back to u
            # Wait: check bit u in adj_mask[v] for v in frontier
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                v = lsb.bit_length() - 1
                f ^= lsb
                av = adj_mask[v]
                if (av >> u) & 1:
                    return True
                nxt |= av
            frontier = nxt & higher
            if not frontier:
                break
    return False


def canon_oriented(adj_mask, n):
    """
    Exact canonical form of an oriented graph on n <= 6 vertices.
    Uses (out_deg, in_deg) partition refinement + permutation over remaining ties.
    Returns an integer encoding the canonical adjacency bitmask (n*n bits).
    """
    # Compute in-degree and out-degree for each vertex
    out_deg = [m.bit_count() for m in adj_mask]
    in_mask = [0] * n
    for i in range(n):
        m = adj_mask[i]
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            m ^= lsb
            in_mask[j] |= (1 << i)
    in_deg = [m.bit_count() for m in in_mask]

    # 1-WL color refinement (2 rounds is enough to shatter almost all graphs)
    colors = [(out_deg[i], in_deg[i]) for i in range(n)]
    for _ in range(2):
        new_colors = []
        for i in range(n):
            out_c = sorted(colors[j] for j in range(n) if (adj_mask[i] >> j) & 1)
            in_c = sorted(colors[j] for j in range(n) if (in_mask[i] >> j) & 1)
            new_colors.append((colors[i], tuple(out_c), tuple(in_c)))
        # Compress colors to ints
        uniq = sorted(set(new_colors))
        cmap = {c: idx for idx, c in enumerate(uniq)}
        colors = [cmap[c] for c in new_colors]
        if len(uniq) == n:
            break

    # Group vertices by color
    groups = defaultdict(list)
    for v, c in enumerate(colors):
        groups[c].append(v)
    ordered_groups = [groups[c] for c in sorted(groups.keys())]

    best = None
    # Iterate over cartesian product of permutations of each color class
    group_perms = [list(itertools.permutations(g)) for g in ordered_groups]
    for prod in itertools.product(*group_perms):
        perm = []
        for p in prod:
            perm.extend(p)
        # perm[new_idx] = old_v
        # Compute adjacency code in new ordering
        # inv[old_v] = new_idx
        inv = [0] * n
        for idx, old_v in enumerate(perm):
            inv[old_v] = idx
        code = 0
        for new_i in range(n):
            old_i = perm[new_i]
            m = adj_mask[old_i]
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


def decode_adj(code, n):
    mask = (1 << n) - 1
    adj = [0] * n
    for i in range(n - 1, -1, -1):
        adj[i] = code & mask
        code >>= n
    return adj


def enumerate_up_to(max_n, max_forb_cycle):
    """
    Inductively enumerate all non-isomorphic oriented graphs on n = 1..max_n
    forbidding directed cycles of length <= max_forb_cycle.
    """
    levels = {1: [0]}  # 1 vertex, no edges
    for n in range(2, max_n + 1):
        t0 = time.time()
        prev = levels[n - 1]
        seen = set()
        # Precompute ternary choices for edges between new vertex (n-1) and 0..n-2
        # 0: none, 1: new -> i, 2: i -> new
        choices = list(itertools.product((0, 1, 2), repeat=n - 1))
        new_bit = 1 << (n - 1)
        for pcode in prev:
            base_adj = decode_adj(pcode, n - 1)
            for ch in choices:
                adj = base_adj + [0]
                new_row = 0
                for i, c in enumerate(ch):
                    if c == 1:
                        new_row |= (1 << i)
                    elif c == 2:
                        adj[i] |= new_bit
                adj[n - 1] = new_row
                # Check ONLY cycles passing through vertex n-1!
                # Since base_adj already has no cycle <= max_forb_cycle,
                # any short cycle MUST pass through vertex n-1!
                # Check if n-1 can reach n-1 in 2..max_forb_cycle steps
                frontier = new_row
                bad = False
                for step in range(2, max_forb_cycle + 1):
                    if not frontier:
                        break
                    nxt = 0
                    f = frontier
                    while f:
                        lsb = f & -f
                        v = lsb.bit_length() - 1
                        f ^= lsb
                        av = adj[v]
                        if av & new_bit:
                            bad = True
                            break
                        nxt |= av
                    if bad:
                        break
                    frontier = nxt
                if bad:
                    continue
                cc = canon_oriented(adj, n)
                seen.add(cc)
        levels[n] = sorted(seen)
        dt = time.time() - t0
        print(f"k={max_forb_cycle}, n={n}: {len(levels[n])} hosts ({dt:.2f}s)", flush=True)
    return levels


if __name__ == "__main__":
    print("=== Cross-check: k=3 (C3-free oriented graphs, expecting n=6 -> 6583) ===")
    l3 = enumerate_up_to(6, 3)
    print("\n=== Target: k=4 ({C3, C4}-free oriented graphs) ===")
    l4 = enumerate_up_to(6, 4)
