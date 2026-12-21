#!/usr/bin/env python3
"""
100% STANDALONE, ZERO-FLOAT, PURE-INTEGER/FRACTION VERIFIER
for Caccetta-Haggkvist k=5 (and general k >= 3) flag-algebra certificates.

Zero imports of float, numpy, scipy, math.sqrt, clarabel, or any solver code.
Self-contained:
  1. AST-audits its own source to confirm no float literals, no float() calls,
     and no numeric/float library imports.
  2. Independently enumerates ALL non-isomorphic oriented graphs on N vertices
     forbidding directed cycles of length <= k from first principles.
  3. Verifies exact out-regularity tables (A, B) and exact flag multiplication
     tables D_b directly from definitions.
  4. Reconstructs each Q_b = W_b^T W_b in exact arbitrary-precision Python ints
     (manifestly PSD since x^T (W^T W) x = ||W x||^2 >= 0!).
  5. Verifies that for EVERY host H in M_N:
       sum_F y_F (A_{F,H} - alpha * B_{F,H}) / (N*(N-1))
       - sum_b (1 / denom_b) * <Q_b, D_b^(H)>  >  0
     strictly!
"""
import ast
import itertools
import json
import sys
from collections import defaultdict
from fractions import Fraction


def ast_audit_self(path):
    with open(path, "r") as f:
        src = f.read()
    tree = ast.parse(src)
    forbidden_imports = {"numpy", "scipy", "math", "clarabel", "cvxpy", "scs", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_imports:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                raise AssertionError(f"Forbidden import from: {node.module}")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found: {node.value}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call found!")
    return True


def factorial_int(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def lcm_int(a, b):
    return (a // gcd_int(a, b)) * b


def popcount(m):
    c = 0
    while m:
        m &= m - 1
        c += 1
    return c


def decode_adj(code, n):
    mask = (1 << n) - 1
    adj = [0] * n
    for i in range(n - 1, -1, -1):
        adj[i] = code & mask
        code >>= n
    return adj


def canon_oriented(adj, n):
    out_deg = [popcount(m) for m in adj]
    in_mask = [0] * n
    for i in range(n):
        m = adj[i]
        while m:
            lsb = m & -m
            j = lsb.bit_length() - 1
            m ^= lsb
            in_mask[j] |= (1 << i)
    in_deg = [popcount(m) for m in in_mask]
    colors = [(out_deg[i], in_deg[i]) for i in range(n)]
    for _ in range(2):
        nc = []
        for i in range(n):
            oc = sorted(colors[j] for j in range(n) if (adj[i] >> j) & 1)
            ic = sorted(colors[j] for j in range(n) if (in_mask[i] >> j) & 1)
            nc.append((colors[i], tuple(oc), tuple(ic)))
        uniq = sorted(set(nc))
        cmap = {c: idx for idx, c in enumerate(uniq)}
        colors = [cmap[c] for c in nc]
        if len(uniq) == n:
            break
    groups = defaultdict(list)
    for v, c in enumerate(colors):
        groups[c].append(v)
    og = [groups[c] for c in sorted(groups.keys())]
    best = None
    for prod in itertools.product(*(list(itertools.permutations(g)) for g in og)):
        perm = []
        for p in prod:
            perm.extend(p)
        inv = [0] * n
        for idx, ov in enumerate(perm):
            inv[ov] = idx
        code = 0
        for ni in range(n):
            oi = perm[ni]
            m = adj[oi]
            row = 0
            while m:
                lsb = m & -m
                oj = lsb.bit_length() - 1
                m ^= lsb
                row |= (1 << inv[oj])
            code = (code << n) | row
        if best is None or code < best:
            best = code
    return best


def canon_flag(adj, n, t):
    if n - t <= 1:
        code = 0
        for i in range(n):
            code = (code << n) | adj[i]
        return code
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
        colors[u] = (
            adj[u] & lab_mask,
            in_mask[u] & lab_mask,
            popcount(adj[u] & unlab_mask),
            popcount(in_mask[u] & unlab_mask),
        )
    if len(set(colors.values())) < len(unlab):
        nc = {}
        for u in unlab:
            oc = sorted(colors[v] for v in unlab if (adj[u] >> v) & 1)
            ic = sorted(colors[v] for v in unlab if (in_mask[u] >> v) & 1)
            nc[u] = (colors[u], tuple(oc), tuple(ic))
        colors = nc
    groups = defaultdict(list)
    for u in unlab:
        groups[colors[u]].append(u)
    og = [groups[c] for c in sorted(groups.keys())]
    best = None
    fixed = list(range(t))
    for prod in itertools.product(*(list(itertools.permutations(g)) for g in og)):
        perm = list(fixed)
        for p in prod:
            perm.extend(p)
        inv = [0] * n
        for idx, ov in enumerate(perm):
            inv[ov] = idx
        code = 0
        for ni in range(n):
            oi = perm[ni]
            m = adj[oi]
            row = 0
            while m:
                lsb = m & -m
                oj = lsb.bit_length() - 1
                m ^= lsb
                row |= (1 << inv[oj])
            code = (code << n) | row
        if best is None or code < best:
            best = code
    return best


def induced_sub_adj(adj, verts):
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


def is_valid_oriented_girth_gt_k(adj, n, k):
    for i in range(n):
        if (adj[i] >> i) & 1:
            return False
        for j in range(n):
            if ((adj[i] >> j) & 1) and ((adj[j] >> i) & 1):
                return False
        # Check no directed cycle of length <= k starting at i
        frontier = adj[i]
        for _ in range(2, k + 1):
            if not frontier:
                break
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                v = lsb.bit_length() - 1
                f ^= lsb
                av = adj[v]
                if (av >> i) & 1:
                    return False
                nxt |= av
            frontier = nxt
    return True


def enumerate_hosts(N, max_forb_cycle):
    levels = {1: [0]}
    for n in range(2, N + 1):
        prev = levels[n - 1]
        seen = set()
        choices = list(itertools.product((0, 1, 2), repeat=n - 1))
        new_bit = 1 << (n - 1)
        for pcode in prev:
            base = decode_adj(pcode, n - 1)
            for ch in choices:
                adj = base + [0]
                new_row = 0
                for i, c in enumerate(ch):
                    if c == 1:
                        new_row |= (1 << i)
                    elif c == 2:
                        adj[i] |= new_bit
                adj[n - 1] = new_row
                frontier = new_row
                bad = False
                for _ in range(2, max_forb_cycle + 1):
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
                seen.add(canon_oriented(adj, n))
        levels[n] = sorted(seen)
    return levels


def verify_certificate(cert_path, mutate=False):
    ast_audit_self(__file__)
    print(f"[AST AUDIT] PASS — zero float literals, zero float() calls, zero numeric library imports.")

    with open(cert_path, "r") as f:
        cert = json.load(f)

    N = cert["N"]
    k = cert["k"]
    a_num = cert["alpha_num"]
    a_den = cert["alpha_den"]
    K = cert["K"]
    y_int = list(cert["y_int"])
    blocks_cert = cert["blocks"]

    if not (type(N) is int and N >= 3): raise AssertionError(f"Invalid N: {N}")
    if not (type(k) is int and k >= 3): raise AssertionError(f"Invalid k: {k}")
    if not (type(a_num) is int and a_num > 0): raise AssertionError(f"Non-positive alpha_num: {a_num}")
    if not (type(a_den) is int and a_den > 0): raise AssertionError(f"Non-positive alpha_den: {a_den}")
    if not (a_num < a_den): raise AssertionError(f"Expected 0 < alpha < 1, got {a_num}/{a_den}")
    if not (type(K) is int and K > 0): raise AssertionError(f"Non-positive K: {K}")

    for val in y_int:
        if not (type(val) is int): raise AssertionError(f"Non-integer y_int entry: {type(val)}")

    if mutate:
        # Negative mutation self-test: perturb a single nonzero certificate entry
        # by negating it and verify the checker fails loudly with exit code 1.
        mut_idx = next(i for i, v in enumerate(y_int) if v != 0)
        old_val = y_int[mut_idx]
        y_int[mut_idx] = -old_val
        print(f"[MUTATE] Negative test active: flipped single entry y_int[{mut_idx}] ({old_val} -> {y_int[mut_idx]})")

    alpha = Fraction(a_num, a_den)
    print(f"[CERT] N={N}, k={k}, alpha={alpha} (K={K})")

    levels = enumerate_hosts(N, k)
    hosts_codes = levels[N]
    hosts = [decode_adj(c, N) for c in hosts_codes]
    num_hosts = len(hosts)
    if not (num_hosts == cert["num_hosts"]): raise AssertionError(f"Host count mismatch: {num_hosts} vs {cert['num_hosts']}")
    print(f"[ENUM] Independently enumerated {num_hosts} non-isomorphic oriented hosts on N={N} forbidding cycles <= {k}.")

    # Build exact out-regularity linear constraints
    flag1_map = {}
    A_entries = defaultdict(int)
    B_entries = defaultdict(int)
    for h_idx, adj in enumerate(hosts):
        for v in range(N):
            for u in range(N):
                if u == v:
                    continue
                verts = [v] + [w for w in range(N) if w != v and w != u]
                fc = canon_flag(induced_sub_adj(adj, verts), N - 1, 1)
                fi = flag1_map.get(fc)
                if fi is None:
                    fi = len(flag1_map)
                    flag1_map[fc] = fi
                B_entries[(fi, h_idx)] += 1
                if (adj[v] >> u) & 1:
                    A_entries[(fi, h_idx)] += 1
    if not (len(y_int) == len(flag1_map)): raise AssertionError(f"y_int length mismatch: {len(y_int)} vs {len(flag1_map)}")
    for fc in flag1_map:
        fadj = decode_adj(fc, N - 1)
        if not (is_valid_oriented_girth_gt_k(fadj, N - 1, k)): raise AssertionError(f"Invalid 1-flag canonical code: {fc}")
        if not (canon_flag(fadj, N - 1, 1) == fc): raise AssertionError(f"Non-canonical 1-flag code: {fc}")

    # Common denominator
    denom_eq = N * (N - 1)
    L_den = denom_eq * a_den
    for bc in blocks_cert:
        t = bc["t"]
        m = bc["m"]
        if not (type(t) is int and type(m) is int): raise AssertionError(f"Non-integer block (t, m): {(t, m)}")
        if not (t >= 0 and m > t): raise AssertionError(f"Invalid block (t, m): {(t, m)}")
        s = m - t
        L = 2 * m - t
        if not (L <= N): raise AssertionError(f"Invalid block: 2m - t = {L} > N = {N}")
        expected_denom = factorial_int(N) // (factorial_int(s) * factorial_int(s) * factorial_int(N - L))
        if not (expected_denom == bc["denom"]): raise AssertionError(f"Denom mismatch: {expected_denom} vs {bc['denom']}")
        L_den = lcm_int(L_den, expected_denom)

    host_vals = [0] * num_hosts

    # 1. Exact out-regularity linear contribution
    scale_eq = L_den // (denom_eq * a_den)
    for (fi, hi), cnt in A_entries.items():
        yf = y_int[fi]
        if yf:
            host_vals[hi] += yf * (a_den * cnt) * scale_eq
    for (fi, hi), cnt in B_entries.items():
        yf = y_int[fi]
        if yf:
            host_vals[hi] -= yf * (a_num * cnt) * scale_eq

    # 2. Exact PSD Gram contributions (recomputed per (t, m) from scratch!)
    # Group blocks_cert by (t, m)
    by_tm = defaultdict(list)
    for bc in blocks_cert:
        by_tm[(bc["t"], bc["m"])].append(bc)

    all_verts = tuple(range(N))
    for (t, m), bc_list in by_tm.items():
        s = m - t
        L = 2 * m - t
        denom = factorial_int(N) // (factorial_int(s) * factorial_int(s) * factorial_int(N - L))
        scale_b = L_den // denom

        # Map exact labeled adjacency of each type -> index in bc_list
        type_exact = {}
        for local_idx, bc in enumerate(bc_list):
            if t == 0:
                code = 0
            else:
                tadj = decode_adj(bc["type_code"], t)
                code = 0
                for i in range(t):
                    code = (code << t) | tadj[i]
            if not (code not in type_exact): raise AssertionError(f"Duplicate type_code {code} in (t={t}, m={m})")
            type_exact[code] = local_idx

        flag_maps = [{} for _ in range(len(bc_list))]
        block_counts = [defaultdict(int) for _ in range(len(bc_list))]
        t_tuples = list(itertools.permutations(all_verts, t)) if t > 0 else [()]

        for h_idx, adj in enumerate(hosts):
            for theta in t_tuples:
                if t > 0:
                    tcode = 0
                    for a in theta:
                        au = adj[a]
                        row = 0
                        for j_idx, b in enumerate(theta):
                            if (au >> b) & 1:
                                row |= (1 << j_idx)
                        tcode = (tcode << t) | row
                    li = type_exact.get(tcode)
                    if li is None:
                        continue
                else:
                    li = 0

                rem = [v for v in all_verts if v not in theta]
                s_subsets = list(itertools.combinations(rem, s))
                fmap = flag_maps[li]
                sub_fidx = []
                sub_masks = []
                for S in s_subsets:
                    fc = canon_flag(induced_sub_adj(adj, list(theta) + list(S)), m, t)
                    fi = fmap.get(fc)
                    if fi is None:
                        fi = len(fmap)
                        fmap[fc] = fi
                    sub_fidx.append(fi)
                    sm = 0
                    for v in S:
                        sm |= (1 << v)
                    sub_masks.append(sm)

                bdict = block_counts[li]
                num_sub = len(s_subsets)
                for a in range(num_sub):
                    ma = sub_masks[a]
                    fia = sub_fidx[a]
                    for b in range(num_sub):
                        if (ma & sub_masks[b]) == 0:
                            fib = sub_fidx[b]
                            if fia <= fib:
                                bdict[(h_idx, fia, fib)] += 1

        # Reconstruct exact Q_int = W^T W (manifestly PSD!) and subtract <Q_int, D>
        for li, bc in enumerate(bc_list):
            d = len(flag_maps[li])
            if not (d == bc["dim"]): raise AssertionError(f"Flag dim mismatch for (t={t},m={m}): {d} vs {bc['dim']}")
            expected_tcode = 0 if t == 0 else bc["type_code"]
            for fc in flag_maps[li]:
                fadj = decode_adj(fc, m)
                if not (is_valid_oriented_girth_gt_k(fadj, m, k)): raise AssertionError(f"Invalid sigma-flag code: {fc}")
                if not (canon_flag(fadj, m, t) == fc): raise AssertionError(f"Non-canonical sigma-flag code: {fc}")
                if t > 0:
                    prefix_adj = induced_sub_adj(fadj, list(range(t)))
                    pcode = 0
                    for i in range(t):
                        pcode = (pcode << t) | prefix_adj[i]
                    if not (pcode == expected_tcode): raise AssertionError(f"sigma-flag type prefix mismatch: {pcode} vs {expected_tcode}")
            W = bc["W_int"]
            for row in W:
                if not (len(row) == d): raise AssertionError('Assertion failed')
                for val in row:
                    if not (type(val) is int): raise AssertionError(f"Non-integer W_int entry: {type(val)}")
            Q_int = [[0] * d for _ in range(d)]
            for row in W:
                nz = [(idx, val) for idx, val in enumerate(row) if val != 0]
                for i, vi in nz:
                    Qi = Q_int[i]
                    for j, vj in nz:
                        if j >= i:
                            Qi[j] += vi * vj
            for (h_idx, i, j), cnt in block_counts[li].items():
                qij = Q_int[i][j]
                if qij:
                    mult = 1 if i == j else 2
                    host_vals[h_idx] -= scale_b * mult * cnt * qij

    min_int = min(host_vals)
    max_int = max(host_vals)
    n_pos = sum(1 for v in host_vals if v > 0)
    fnv = 14695981039346656037
    fnv_mask = (1 << 64) - 1
    for v in host_vals:
        for ch in (str(v) + "\n"):
            fnv ^= ord(ch)
            fnv = (fnv * 1099511628211) & fnv_mask
    print(f"[EXACT VERIFY] Positive hosts: {n_pos}/{num_hosts}")
    print(f"[EXACT VERIFY] min_int = {min_int} (> 0? {min_int > 0})")
    print(f"[EXACT VERIFY] max_int = {max_int}")
    print(f"[EXACT VERIFY] Exact lower bound on margin: {Fraction(min_int, K * K * L_den)}")
    print(f"[EXACT VERIFY] All-hosts FNV1a-64 digest: 0x{fnv:x}")
    if min_int <= 0:
        print(f"\n>>> ZERO-FLOAT VERIFICATION FAILED: {num_hosts - n_pos}/{num_hosts} hosts non-positive (min_int = {min_int} <= 0)! <<<", file=sys.stderr)
        sys.exit(1)
    if "min_exact_slack_num" in cert and "min_exact_slack_den" in cert:
        expected_margin = Fraction(cert["min_exact_slack_num"], cert["min_exact_slack_den"])
        actual_margin = Fraction(min_int, K * K * L_den)
        if actual_margin != expected_margin:
            print(f"\n>>> MARGIN MISMATCH: computed {actual_margin} != recorded {expected_margin} <<<", file=sys.stderr)
            sys.exit(1)
    print(f"\n>>> ZERO-FLOAT EXACT VERIFICATION PASSED! <<<")
    print(f"    PROVEN UNCONDITIONALLY (ALL N >= 1): Every oriented graph on n vertices")
    print(f"    with min out-degree >= ({a_num}/{a_den}) * n contains a directed cycle of length <= {k}.")


if __name__ == "__main__":
    args = sys.argv[1:]
    mutate_flag = "--mutate" in args
    pos_args = [a for a in args if a != "--mutate"]
    if len(pos_args) != 1:
        print("Usage: verify_zero_float.py <cert.json> [--mutate]", file=sys.stderr)
        sys.exit(2)
    verify_certificate(pos_args[0], mutate=mutate_flag)
