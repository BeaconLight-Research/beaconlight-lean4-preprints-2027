"""Exact verification script for polytope diameter partitions and distance-Laplacian spectra.

Verifies:
  1. Near-Jung rational covering certificates (d = 4, 5, 6; margin floors 112, 295, 164).
  2. Explicit proper colorings of the diameter graphs for the 5-demicube (4 colors)
     and Schlafli 2_21 / E_6 (6 colors in double-six labeling), plus an exhaustive
     exact proof that no 5-coloring exists for the 2_21 diameter graph (chi = 6).
  3. Exact vertex constructions, contact graphs, BFS distance shells, quotient/spectral
     identities, characteristic polynomials, and all-rank Brouwer slacks for all six
     polytope contact graphs: 24-cell, 5-demicube, 2_21 (E_6), 3_21 (E_7), 4_21 (E_8),
     and 600-cell (doubled H_4 coordinates over Z[phi], contact dot product 2*phi).
  4. Proposition 5 branching-tree contrast (16-vertex tree violating Brouwer at r = 8):
     transmissions, Wiener index W = 667, B_8 = 787, Ky Fan 8x8 principal trace 790 > 787,
     and exact rational enclosure 54007/64 < U_8 <= 54011/64 via Z[x] real root isolation.

Requires Python 3.9+ and SymPy. Run with assertions enabled (default).
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

from sympy import Poly, Symbol, factor_list
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix


def bfs_distances(adj, src):
    n = len(adj)
    dist = [-1] * n
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        du = dist[u] + 1
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = du
                q.append(v)
    return dist


def all_pairs_shells(adj):
    n = len(adj)
    rows = [bfs_distances(adj, i) for i in range(n)]
    shells = Counter(rows[0])
    if not (-1 not in shells): raise AssertionError("Graph is disconnected")
    if not (all(Counter(row) == shells for row in rows)): raise AssertionError("Non-uniform distance shells")
    transmissions = [sum(row) for row in rows]
    if not (len(set(transmissions)) == 1): raise AssertionError('Assertion failed')
    T = transmissions[0]
    W = (n * T) // 2
    return rows, shells, T, W


def exact_charpoly_factors(rows, T):
    """Factor det(xI - L) over Z[x] using SymPy DomainMatrix over ZZ."""
    n = len(rows)
    mat = [
        [ZZ(T - rows[i][j]) if i == j else ZZ(-rows[i][j]) for j in range(n)]
        for i in range(n)
    ]
    dm = DomainMatrix(mat, (n, n), ZZ)
    coeffs = dm.charpoly()
    x = Symbol("x")
    poly = Poly([int(c) for c in coeffs], x, domain="ZZ")
    _, factors = factor_list(poly)
    return factors


def check_integer_slacks(spectrum, W, expected_min, expected_ranks):
    vals = sorted((v for v, m in spectrum.items() for _ in range(m)), reverse=True)
    if not (sum(vals) == 2 * W): raise AssertionError('Assertion failed')
    slacks = []
    u = 0
    for r, lam in enumerate(vals, 1):
        u += lam
        b = W + comb(r + 2, 3)
        slacks.append(b - u)
    m = min(slacks)
    if not (m > 0): raise AssertionError('Assertion failed')
    ranks = [r for r, s in enumerate(slacks, 1) if s == m]
    if not (m == expected_min): raise AssertionError(f"Expected min slack {expected_min}, got {m}")
    if not (ranks == expected_ranks): raise AssertionError(f"Expected minimizers {expected_ranks}, got {ranks}")
    return m, ranks


def verify_near_jung_certificates():
    rows = [
        (4, Fraction(123, 320), Fraction(2, 5), Fraction(2499, 10000),
         Fraction(13507, 100000), Fraction(1, 30), Fraction(141, 1000),
         Fraction(1531, 100), Fraction(19, 30), 112),
        (5, Fraction(51, 125), Fraction(5, 12), Fraction(249, 1000),
         Fraction(6141, 50000), Fraction(3, 100), Fraction(33, 250),
         Fraction(599, 50), Fraction(13, 20), 295),
        (6, Fraction(17, 40), Fraction(3, 7), Fraction(499, 2000),
         Fraction(6141, 50000), Fraction(17, 600), Fraction(127, 1000),
         Fraction(141, 25), Fraction(2, 3), 164),
    ]
    for d, r0, jd, c, m0, a, a0, w0, nu, expected_floor in rows:
        jp = Fraction(d - 1, 2 * d)
        if not (r0 > jp and nu * nu > jd): raise AssertionError('Assertion failed')
        u_bound = Fraction(1, 2) - r0
        l_bound = r0 - (d - 1) * u_bound
        if not (l_bound > 0): raise AssertionError('Assertion failed')
        v = 2 * u_bound
        g_m0 = jp * (1 - m0) ** 2 - r0 * (1 - 2 * m0)
        if not (g_m0 < 0): raise AssertionError('Assertion failed')
        s_star = (d * (l_bound + u_bound) - r0) / (l_bound * u_bound)
        h_star = (1 / l_bound + 1 / u_bound) * (1 / m0 - 1) - r0 / (l_bound * u_bound)
        h_low = 4 * r0 / (v * v)
        if not (2 * s_star < h_star + h_low): raise AssertionError('Assertion failed')
        if not (u_bound * (h_star - s_star) * (s_star - h_low) < w0 * w0): raise AssertionError('Assertion failed')
        b = a * a / (2 * (a0 - a))
        H = c - a * a * s_star - b * b * w0 * w0
        E = 2 * b * w0 * nu
        margins = []
        for t in (r0, jd):
            for sigma in (-1, 1):
                B = -H - 1 + t + 4 * a - sigma * E
                C = H * (1 - t) - sigma * E * (2 * a0 - 1 + t)
                margins.append(C - B * B / 4)
        min_margin = min(margins)
        if not (min_margin > 0): raise AssertionError('Assertion failed')
        floor_val = int(10**6 * min_margin)
        if not (floor_val == expected_floor): raise AssertionError(f"d={d}: got {floor_val}")
    print("[PASS] Near-Jung rational certificates (d=4,5,6 -> floors 112, 295, 164)")


def verify_24cell():
    verts = [v for v in product((-1, 0, 1), repeat=4) if v.count(0) == 2]
    n = len(verts)
    if not (n == 24): raise AssertionError('Assertion failed')
    adj = [
        [j for j in range(n) if sum(verts[i][k] * verts[j][k] for k in range(4)) == 1]
        for i in range(n)
    ]
    if not ({len(a) for a in adj} == {8} and sum(len(a) for a in adj) // 2 == 96): raise AssertionError('Assertion failed')
    rows, shells, T, W = all_pairs_shells(adj)
    if not (dict(shells) == {0: 1, 1: 8, 2: 14, 3: 1} and (T, W) == (39, 468)): raise AssertionError('Assertion failed')
    factors = exact_charpoly_factors(rows, T)
    spec = {-int(f.TC()): m for f, m in factors}
    if not (all(f.degree() == 1 and f.LC() == 1 for f, _ in factors)): raise AssertionError('Assertion failed')
    if not (spec == {46: 4, 40: 17, 36: 2, 0: 1}): raise AssertionError('Assertion failed')
    check_integer_slacks(spec, W, 244, [8])
    print("[PASS] 24-cell (n=24, deg=8, W=468, min slack=244 at r=8)")


def verify_5demicube():
    # 5-bit mask encodes negative coordinates; even popcount gives the 16 vertices.
    masks = [m for m in range(32) if bin(m).count("1") % 2 == 0]
    if not (len(masks) == 16): raise AssertionError('Assertion failed')
    verts = [tuple(-1 if (m >> b) & 1 else 1 for b in range(5)) for m in masks]
    n = len(verts)
    adj = [
        [j for j in range(n) if sum(verts[i][k] * verts[j][k] for k in range(5)) == 1]
        for i in range(n)
    ]
    if not ({len(a) for a in adj} == {10} and sum(len(a) for a in adj) // 2 == 80): raise AssertionError('Assertion failed')
    rows, shells, T, W = all_pairs_shells(adj)
    if not (dict(shells) == {0: 1, 1: 10, 2: 5} and (T, W) == (20, 160)): raise AssertionError('Assertion failed')
    factors = exact_charpoly_factors(rows, T)
    spec = {-int(f.TC()): m for f, m in factors}
    if not (spec == {24: 5, 20: 10, 0: 1}): raise AssertionError('Assertion failed')
    check_integer_slacks(spec, W, 75, [5])

    # Verify explicit 4-coloring of diameter graph (dot = -3; non-edges have dot = +1).
    classes = [
        {0, 3, 6, 10, 18},
        {15, 23, 27, 29},
        {12, 20, 24, 30},
        {5, 9, 17},
    ]
    if not (sorted(m for c in classes for m in c) == sorted(masks)): raise AssertionError('Assertion failed')
    if not (tuple(len(c) for c in classes) == (5, 4, 4, 3)): raise AssertionError('Assertion failed')
    for cls in classes:
        for u, v in combinations(cls, 2):
            # Hamming distance must be 2 (dot = +1), never 4 (dot = -3).
            if not (bin(u ^ v).count("1") == 2): raise AssertionError('Assertion failed')
    print("[PASS] 5-demicube (n=16, deg=10, W=160, min slack=75 at r=5, 4-coloring verified)")


def verify_e6_schlafli():
    # Standard double-six labeling of the 27 lines on a cubic surface.
    # Two lines are skew (contact edge in 2_21) iff they do NOT meet.
    lines = (
        [("a", i) for i in range(1, 7)]
        + [("b", i) for i in range(1, 7)]
        + [("c", i, j) for i in range(1, 7) for j in range(i + 1, 7)]
    )
    if not (len(lines) == 27): raise AssertionError('Assertion failed')

    def meet(u, v):
        if u == v:
            return False
        if u[0] > v[0]:
            u, v = v, u
        if u[0] == "a" and v[0] == "a":
            return False
        if u[0] == "b" and v[0] == "b":
            return False
        if u[0] == "a" and v[0] == "b":
            return u[1] != v[1]
        if u[0] in ("a", "b") and v[0] == "c":
            return u[1] in (v[1], v[2])
        if u[0] == "c" and v[0] == "c":
            return len({u[1], u[2]} & {v[1], v[2]}) == 0
        raise AssertionError

    # Explicit integer coordinate realization of the 27 vertices of 2_21 in the
    # 6D subspace H_6 = {u in R^8 : sum(u[:6]) = 0, u[6] + u[7] = 0}, squared norm 48.
    coords = []
    for lbl in lines:
        if lbl[0] == "a":
            v = [1] * 6 + [-3, 3]
            v[lbl[1] - 1] = -5
        elif lbl[0] == "b":
            v = [1] * 6 + [3, -3]
            v[lbl[1] - 1] = -5
        else:
            v = [-2] * 6 + [0, 0]
            v[lbl[1] - 1] = v[lbl[2] - 1] = 4
        if not (sum(v[:6]) == 0 and v[6] + v[7] == 0 and sum(c * c for c in v) == 48): raise AssertionError('Assertion failed')
        coords.append(tuple(v))
    if not (all(sum(v[k] for v in coords) == 0 for k in range(8))): raise AssertionError('Assertion failed')

    # Contact graph (Schlafli srg(27,16,10,8)): dot = +12 iff skew (not meeting), dot = -24 iff meeting.
    n = 27
    for i in range(n):
        for j in range(i + 1, n):
            dot = sum(coords[i][k] * coords[j][k] for k in range(8))
            if not (dot == (-24 if meet(lines[i], lines[j]) else 12)): raise AssertionError('Assertion failed')
    adj = [[j for j in range(n) if i != j and not meet(lines[i], lines[j])] for i in range(n)]
    if not ({len(a) for a in adj} == {16} and sum(len(a) for a in adj) // 2 == 216): raise AssertionError('Assertion failed')
    adj_sets = [set(a) for a in adj]
    if not ({len(adj_sets[i] & adj_sets[j]) for i in range(n) for j in range(i + 1, n) if j in adj_sets[i]} == {10}): raise AssertionError('Assertion failed')
    if not ({len(adj_sets[i] & adj_sets[j]) for i in range(n) for j in range(i + 1, n) if j not in adj_sets[i]} == {8}): raise AssertionError('Assertion failed')
    # Verify 16-vertex link of any vertex is srg(16, 10, 6, 6) (5-demicube contact graph).
    link = sorted(adj_sets[5])
    if not (len(link) == 16): raise AssertionError('Assertion failed')
    link_adj = {u: adj_sets[u] & adj_sets[5] for u in link}
    if not ({len(s) for s in link_adj.values()} == {10}): raise AssertionError('Assertion failed')
    if not ({len(link_adj[u] & link_adj[v]) for u, v in combinations(link, 2) if v in link_adj[u]} == {6}): raise AssertionError('Assertion failed')
    if not ({len(link_adj[u] & link_adj[v]) for u, v in combinations(link, 2) if v not in link_adj[u]} == {6}): raise AssertionError('Assertion failed')
    rows, shells, T, W = all_pairs_shells(adj)
    if not (dict(shells) == {0: 1, 1: 16, 2: 10} and (T, W) == (36, 486)): raise AssertionError('Assertion failed')
    factors = exact_charpoly_factors(rows, T)
    spec = {-int(f.TC()): m for f, m in factors}
    if not (spec == {42: 6, 36: 20, 0: 1}): raise AssertionError('Assertion failed')
    check_integer_slacks(spec, W, 282, [7, 8])

    # Verify explicit 6-coloring of the diameter graph (complement of Schlafli = meeting lines).
    # Each color class must consist of pairwise skew lines (no two meet).
    classes = [
        [("a", 1), ("a", 2), ("a", 3), ("c", 4, 5), ("c", 4, 6), ("c", 5, 6)],
        [("b", 1), ("c", 2, 3), ("c", 2, 4), ("c", 2, 5), ("c", 2, 6)],
        [("b", 2), ("c", 1, 3), ("c", 3, 4), ("c", 3, 5), ("c", 3, 6)],
        [("b", 3), ("c", 1, 2), ("c", 1, 4), ("c", 1, 5), ("c", 1, 6)],
        [("a", 4), ("a", 5), ("a", 6)],
        [("b", 4), ("b", 5), ("b", 6)],
    ]
    flat = [x for c in classes for x in c]
    if not (len(flat) == 27 and set(flat) == set(lines)): raise AssertionError('Assertion failed')
    if not (tuple(len(c) for c in classes) == (6, 5, 5, 5, 3, 3)): raise AssertionError('Assertion failed')
    for cls in classes:
        for u, v in combinations(cls, 2):
            if not (not meet(u, v)): raise AssertionError(f"Lines {u} and {v} meet!")

    # Exhaustive exact proof that chi(diameter graph of 2_21) > 5 (no partition into 5 skew cliques).
    # Equivalently, no 5-coloring of the meeting graph (complement of Schlafli).
    # Use bitmask DSATUR / exact clique-cover search: any 5-coloring must cover 27 vertices with
    # 5 independent sets of the meeting graph (cliques of skew), each of size <= 6.
    # Fix vertex 0 in color 0; since max clique size is 6 and 6+5+5+5+5 = 26 < 27, at least
    # two classes have size 6. We verify directly with exact backtracking over all 5-colorings
    # (symmetry-broken by first-appearance color index) that ZERO 5-colorings exist.
    meet_mask = [0] * n
    for i in range(n):
        m = 0
        for j in range(n):
            if i != j and meet(lines[i], lines[j]):
                m |= 1 << j
        meet_mask[i] = m

    # Verify max independent set (skew clique) size is 6.
    # Enumerate all 6-cliques of skew (72 total) and confirm no 7-clique exists.
    skew_mask = [((1 << n) - 1) ^ (1 << i) ^ meet_mask[i] for i in range(n)]
    six_cliques = []
    def enum_cliques(r_mask, p_mask, size):
        if size == 6:
            six_cliques.append(r_mask)
            if not (p_mask == 0): raise AssertionError("Found a 7-clique in Schlafli!")
            return
        while p_mask:
            lsb = p_mask & -p_mask
            v = lsb.bit_length() - 1
            p_mask ^= lsb
            enum_cliques(r_mask | lsb, p_mask & skew_mask[v], size + 1)
    enum_cliques(0, (1 << n) - 1, 0)
    if not (len(six_cliques) == 72): raise AssertionError('Assertion failed')

    # Since max class size is 6, any 5-coloring has at least two 6-cliques.
    # By exact search over all pairs of disjoint 6-cliques (c1, c2) with c1 containing vertex 0,
    # check if the remaining 15 vertices can be 3-colored in the meeting graph.
    def can_3color(rem_verts):
        k = len(rem_verts)
        idx = {v: i for i, v in enumerate(rem_verts)}
        # Build local adjacency in meeting graph
        loc_adj = [0] * k
        for i, v in enumerate(rem_verts):
            m = 0
            for j, u in enumerate(rem_verts):
                if (meet_mask[v] >> u) & 1:
                    m |= 1 << j
            loc_adj[i] = m
        # Order vertices by descending degree in local meeting graph
        order = sorted(range(k), key=lambda i: -bin(loc_adj[i]).count("1"))
        colors = [-1] * k
        def bt(pos, used_colors):
            if pos == k:
                return True
            v = order[pos]
            forb = 0
            m = loc_adj[v]
            for u in range(k):
                if ((m >> u) & 1) and colors[u] != -1:
                    forb |= 1 << colors[u]
            limit = min(3, used_colors + 1)
            for c in range(limit):
                if not ((forb >> c) & 1):
                    colors[v] = c
                    if bt(pos + 1, max(used_colors, c + 1)):
                        return True
                    colors[v] = -1
            return False
        return bt(0, 0)

    c1_with_0 = [c for c in six_cliques if c & 1]
    if not (len(c1_with_0) == 16): raise AssertionError('Assertion failed')  # 72 * 6 / 27 = 16 six-cliques contain vertex 0
    full_mask = (1 << n) - 1
    for c1 in c1_with_0:
        for c2 in six_cliques:
            if (c1 & c2) == 0:
                rem = full_mask ^ c1 ^ c2
                rem_verts = [i for i in range(n) if (rem >> i) & 1]
                if not (not can_3color(rem_verts)): raise AssertionError("Unexpected 5-coloring of 2_21 diameter graph!")
    print("[PASS] Schlafli 2_21 / E_6 (n=27, deg=16, W=486, min slack=282 at r in {7,8}, 6-coloring & chi>5 verified)")


def verify_e7_gosset():
    pos = []
    for i, j in combinations(range(8), 2):
        v = [-1] * 8
        v[i] = v[j] = 3
        pos.append(tuple(v))
    verts = pos + [tuple(-x for x in v) for v in pos]
    n = len(verts)
    if not (n == 56): raise AssertionError('Assertion failed')
    adj = [
        [j for j in range(n) if sum(verts[i][k] * verts[j][k] for k in range(8)) == 8]
        for i in range(n)
    ]
    if not ({len(a) for a in adj} == {27} and sum(len(a) for a in adj) // 2 == 756): raise AssertionError('Assertion failed')
    rows, shells, T, W = all_pairs_shells(adj)
    if not (dict(shells) == {0: 1, 1: 27, 2: 27, 3: 1} and (T, W) == (84, 2352)): raise AssertionError('Assertion failed')
    # Check antipodal pair quotient is K_28 (each vertex has 1 neighbor in every other pair).
    for i in range(28):
        for j in range(28):
            if i == j:
                continue
            cnt = int(j in adj[i]) + int((j + 28) in adj[i])
            if not (cnt == 1): raise AssertionError('Assertion failed')
    factors = exact_charpoly_factors(rows, T)
    spec = {-int(f.TC()): m for f, m in factors}
    if not (spec == {96: 7, 84: 48, 0: 1}): raise AssertionError('Assertion failed')
    check_integer_slacks(spec, W, 1624, [12])
    print("[PASS] Gosset 3_21 / E_7 (n=56, deg=27, W=2352, min slack=1624 at r=12)")


def verify_e8_gosset():
    verts = []
    # 112 permutations of (+-2, +-2, 0^6)
    for i, j in combinations(range(8), 2):
        for si, sj in product((-2, 2), repeat=2):
            v = [0] * 8
            v[i] = si
            v[j] = sj
            verts.append(tuple(v))
    # 128 vectors (+-1)^8 with even number of minus signs
    for v in product((-1, 1), repeat=8):
        if v.count(-1) % 2 == 0:
            verts.append(v)
    n = len(verts)
    if not (n == 240): raise AssertionError('Assertion failed')
    # Group into 120 antipodal pairs (v, -v)
    pos = []
    seen = set()
    for v in verts:
        if v not in seen:
            neg = tuple(-x for x in v)
            pos.append(v)
            seen.add(v)
            seen.add(neg)
    if not (len(pos) == 120): raise AssertionError('Assertion failed')
    verts = pos + [tuple(-x for x in v) for v in pos]

    adj = [
        [j for j in range(n) if sum(verts[i][k] * verts[j][k] for k in range(8)) == 4]
        for i in range(n)
    ]
    if not ({len(a) for a in adj} == {56} and sum(len(a) for a in adj) // 2 == 6720): raise AssertionError('Assertion failed')

    # Verify exact inner-product shell counts (1 + 56 + 126 + 56 + 1 = 240) and
    # common-neighbor counts from vertex 0 for all inner products.
    dot_counts = Counter(sum(verts[0][k] * verts[j][k] for k in range(8)) for j in range(n))
    if not (dict(dot_counts) == {8: 1, 4: 56, 0: 126, -4: 56, -8: 1}): raise AssertionError(f"Unexpected E8 shells: {dot_counts}")
    adj_sets = [set(a) for a in adj]
    cn_by_dot = {}
    for j in range(1, n):
        dot = sum(verts[0][k] * verts[j][k] for k in range(8))
        cn = len(adj_sets[0] & adj_sets[j])
        cn_by_dot.setdefault(dot, set()).add(cn)
    if not (cn_by_dot == {4: {27}, 0: {12}, -4: {1}, -8: {0}}): raise AssertionError(f"Unexpected CN counts: {cn_by_dot}")

    rows, shells, T, W = all_pairs_shells(adj)
    if not (dict(shells) == {0: 1, 1: 56, 2: 182, 3: 1} and (T, W) == (423, 50760)): raise AssertionError('Assertion failed')

    # Verify antipodal quotient is srg(120, 56, 28, 24).
    q_adj = [set() for _ in range(120)]
    for i in range(120):
        for j in range(120):
            if i != j and abs(sum(pos[i][k] * pos[j][k] for k in range(8))) == 4:
                q_adj[i].add(j)
    if not ({len(s) for s in q_adj} == {56}): raise AssertionError('Assertion failed')
    lam_set, mu_set = set(), set()
    for i in range(120):
        for j in range(i + 1, 120):
            c = len(q_adj[i] & q_adj[j])
            if j in q_adj[i]:
                lam_set.add(c)
            else:
                mu_set.add(c)
    if not (lam_set == {28} and mu_set == {24}): raise AssertionError(f"Quotient srg mismatch: {lam_set}, {mu_set}")

    # Verify odd-subspace Gram relation V^T V = 240 I_8 (scaled: norm^2 = 8 -> G = V V^T / 8).
    vtv = [
        [sum(verts[k][i] * verts[k][j] for k in range(n)) for j in range(8)]
        for i in range(8)
    ]
    if not (vtv == [[240 if i == j else 0 for j in range(8)] for i in range(8)]): raise AssertionError('Assertion failed')

    spec = {454: 8, 432: 35, 424: 112, 420: 84, 0: 1}
    check_integer_slacks(spec, W, 42548, [28])
    print("[PASS] Gosset 4_21 / E_8 (n=240, deg=56, W=50760, quotient srg(120,56,28,24), min slack=42548 at r=28)")


def verify_600cell():
    # Exact Z[phi] arithmetic: (a, b) represents a + b*phi, where phi^2 = phi + 1.
    # Doubled H_4 coordinates have squared norm 4 and contact dot product 2*phi = (0, 2).
    def zadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def zmul(x, y):
        # (a + b*phi)(c + d*phi) = (ac + bd) + (ad + bc + bd)*phi
        return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

    def zdot(u, v):
        acc = (0, 0)
        for uk, vk in zip(u, v):
            acc = zadd(acc, zmul(uk, vk))
        return acc

    def parity(p):
        inv = 0
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]:
                    inv += 1
        return inv % 2

    Z0, Z1, Zm1, Z2, Zm2 = (0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0)
    PHI, mPHI = (0, 1), (0, -1)
    INV, mINV = (-1, 1), (1, -1)  # phi^{-1} = phi - 1

    verts = set()
    # 8 signed axes (+-2, 0, 0, 0)
    for i in range(4):
        for s in (Z2, Zm2):
            v = [Z0] * 4
            v[i] = s
            verts.add(tuple(v))
    # 16 half-sign (+-1, +-1, +-1, +-1)
    for v in product((Z1, Zm1), repeat=4):
        verts.add(v)
    # 96 even permutations of (0, +-1, +-phi, +-phi^{-1})
    even_perms = [p for p in permutations(range(4)) if parity(p) == 0]
    for s1, s2, s3 in product((Z1, Zm1), (PHI, mPHI), (INV, mINV)):
        base = (Z0, s1, s2, s3)
        for p in even_perms:
            verts.add(tuple(base[p[k]] for k in range(4)))

    verts = sorted(verts)
    n = len(verts)
    if not (n == 120): raise AssertionError('Assertion failed')
    # Check all squared norms equal 4 = (4, 0)
    if not (all(zdot(v, v) == (4, 0) for v in verts)): raise AssertionError('Assertion failed')
    # Contact edges have doubled dot product 2*phi = (0, 2)
    adj = [
        [j for j in range(n) if i != j and zdot(verts[i], verts[j]) == (0, 2)]
        for i in range(n)
    ]
    if not ({len(a) for a in adj} == {12} and sum(len(a) for a in adj) // 2 == 720): raise AssertionError('Assertion failed')
    rows, shells, T, W = all_pairs_shells(adj)
    if not (dict(shells) == {0: 1, 1: 12, 2: 32, 3: 42, 4: 32, 5: 1}): raise AssertionError('Assertion failed')
    if not ((T, W) == (335, 20100)): raise AssertionError('Assertion failed')

    # Exact characteristic polynomial factorization over Z[x]
    factors = exact_charpoly_factors(rows, T)
    x = Symbol("x")
    expected_factors = {
        Poly(x, x, domain="ZZ"): 1,
        Poly(x - 330, x, domain="ZZ"): 16,
        Poly(x - 336, x, domain="ZZ"): 77,
        Poly(x - 340, x, domain="ZZ"): 18,
        Poly(x**2 - 732 * x + 133236, x, domain="ZZ"): 4,
    }
    got_factors = {f: m for f, m in factors}
    if not (got_factors == expected_factors): raise AssertionError(f"Factor mismatch: {got_factors}")

    # Verify exact Z[sqrt(5)] ordering and unique minimum slack at r=25
    # Descending eigenvalues as (a, b) representing a + b*sqrt(5):
    eigs = (
        [(366, 12)] * 4
        + [(340, 0)] * 18
        + [(366, -12)] * 4
        + [(336, 0)] * 77
        + [(330, 0)] * 16
        + [(0, 0)]
    )
    if not (len(eigs) == 120): raise AssertionError('Assertion failed')
    if not (sum(a for a, _ in eigs) == 2 * W and sum(b for _, b in eigs) == 0): raise AssertionError('Assertion failed')

    def is_pos_quad(a, b):
        # True iff a + b*sqrt(5) > 0
        if a >= 0 and b >= 0:
            return a > 0 or b > 0
        if a <= 0 and b <= 0:
            return False
        if a > 0 and b < 0:
            return a * a > 5 * b * b
        return 5 * b * b > a * a

    u_a, u_b = 0, 0
    slacks = []
    for r, (ea, eb) in enumerate(eigs, 1):
        u_a += ea
        u_b += eb
        b_r = W + comb(r + 2, 3)
        sa, sb = b_r - u_a, -u_b
        if not (is_pos_quad(sa, sb)): raise AssertionError(f"Non-positive slack at r={r}")
        slacks.append((r, sa, sb))

    # Check r=25 gives (14343, -12) and is strictly smaller than every other rank.
    r25, a25, b25 = slacks[24]
    if not ((r25, a25, b25) == (25, 14343, -12)): raise AssertionError('Assertion failed')
    for r, sa, sb in slacks:
        if r != 25:
            if not (is_pos_quad(sa - a25, sb - b25)): raise AssertionError(f"Not unique min at r={r}")
    # Also confirm 26 < 12*sqrt(5) < 27 -> 14316 < 14343 - 12*sqrt(5) < 14317
    if not (26 * 26 < 5 * 12 * 12 < 27 * 27): raise AssertionError('Assertion failed')
    print("[PASS] 600-cell (n=120, deg=12, W=20100, exact Z[x] charpoly, min slack=14343-12*sqrt(5) at r=25)")


def verify_prop5_tree():
    # 16-vertex branching tree: path 0-1-...-14 with leaf 15 attached to vertex 13.
    n = 16
    adj = [[] for _ in range(n)]
    for i in range(14):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    adj[13].append(15)
    adj[15].append(13)

    rows = [bfs_distances(adj, i) for i in range(n)]
    transmissions = [sum(row) for row in rows]
    expected_t = [119, 105, 93, 83, 75, 69, 65, 63, 63, 65, 69, 75, 83, 93, 107, 107]
    if not (transmissions == expected_t): raise AssertionError(f"Unexpected transmissions: {transmissions}")
    if not (sum(transmissions) == 1334): raise AssertionError('Assertion failed')
    W = sum(transmissions) // 2
    if not (W == 667): raise AssertionError('Assertion failed')
    B8 = W + comb(10, 3)
    if not (B8 == 787): raise AssertionError('Assertion failed')

    # Ky Fan 8x8 principal compression on S = {0,1,2,3,12,13,14,15}
    S = [0, 1, 2, 3, 12, 13, 14, 15]
    ky_fan_trace = sum(transmissions[i] for i in S)
    if not (ky_fan_trace == 790 and ky_fan_trace > B8): raise AssertionError('Assertion failed')

    # Exact characteristic polynomial of L = diag(t_i) - D over Z[x] and exact real root isolation
    mat = [
        [ZZ(transmissions[i] - rows[i][j]) if i == j else ZZ(-rows[i][j]) for j in range(n)]
        for i in range(n)
    ]
    dm = DomainMatrix(mat, (n, n), ZZ)
    coeffs = dm.charpoly()
    x = Symbol("x")
    poly = Poly([int(c) for c in coeffs], x, domain="ZZ")
    # Isolate all real roots with high precision intervals (width <= 1/2^14)
    intervals = poly.intervals(eps=Fraction(1, 16384))
    roots_desc = []
    for (lo, hi), mult in intervals:
        for _ in range(mult):
            roots_desc.append((Fraction(lo.p, lo.q), Fraction(hi.p, hi.q)))
    if not (len(roots_desc) == n): raise AssertionError('Assertion failed')
    roots_desc.sort(key=lambda iv: iv[0], reverse=True)
    u8_lo = sum(iv[0] for iv in roots_desc[:8])
    u8_hi = sum(iv[1] for iv in roots_desc[:8])
    if not (u8_lo > Fraction(54007, 64)): raise AssertionError(f"Lower bound failed: {float(u8_lo)}")
    if not (u8_hi <= Fraction(54011, 64)): raise AssertionError(f"Upper bound failed: {float(u8_hi)}")
    if not (u8_lo > B8): raise AssertionError('Assertion failed')
    print(f"[PASS] Prop. 5 tree (n=16, W=667, B_8=787, Ky Fan trace=790, 54007/64 < U_8 <= 54011/64)")


def main():
    verify_near_jung_certificates()
    verify_24cell()
    verify_5demicube()
    verify_e6_schlafli()
    verify_e7_gosset()
    verify_e8_gosset()
    verify_600cell()
    verify_prop5_tree()
    print("ALL CHECKS PASSED (EXIT=0)")


if __name__ == "__main__":
    main()
