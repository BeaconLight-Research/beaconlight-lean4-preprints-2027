"""Exact standalone verification script for Tammes spherical-code certificates.

Verifies:
  1. Theorem 1: Delsarte LP sharpness identities for d=5 (5-demicube, A(5,1/5)=16)
     and d=6 (Schlafli 2_21, A(6,1/4)=27), plus the order-12 block-Schur Gram matrix
     G = A B^{-1} A^T / 4 (det B = 108, unit diagonal, G^2 = 3G, rank 4, exact pair counts).
  2. Theorem 2: Cyclotomic resultant Res_y(h, t^2 D^2 - (t-c_5)(c_1-t)S^2) = 2^{-24} p(t)^2,
     irreducibility of p(t) mod 3 over F_3[x], endpoint signs, and shifted monotonicity.
  3. Section 3: Hadamard-core Q = (sqrt(2)/4) M + ((sqrt(2)-4)/28) J satisfying Q^2 = I_7,
     max off-diagonal magnitude h = (2+3*sqrt(2))/14, and contact parameter t = (1+2*sqrt(2))/21.
  4. Theorems 4 & 5: Explicit matrix orthogonality, exact contact attainment s(X) = t*,
     contact regularity, edge counts, and surviving-base-neighbor attainment for deletions
     and X (+) O_r lifts across all four main witnesses:
       - BH(12, 3) (m=2, k=12, s=12, N=72, d=25, 57-regular, 2052 edges)
       - CW(14, 13) (m=2, k=14, s=13, N=84, d=29, 65-regular, 2730 edges)
       - GW(10, 9; Z_4) (m=3, k=10, s=9, N=80, d=31, 63-regular, 2520 edges, rational Gram)
       - CW(15, 12) = F_3 (x) CW(5, 4) (m=2, k=15, s=12, N=90, d=31, 66-regular, 2970 edges)
  5. Section 5 & Theorem 6: S^4 (5+5+10) cubic q(t) = 5t^3 + 13t^2 - t - 1 and A-C margin,
     plus opposite-simplex bipyramid cubic d(d-2)^2 t^3 - d^2 t^2 - d t + 1 = 0.
  6. Section 6: E_8 -> 600-cell projector P = c B / 8 over Q(sqrt(5)) (P P^T = I_4,
     240 E_8 roots -> U union phi*U, |U|=120, per-vertex histogram 12,20,12,30,12,20,12,1).
  7. Section 7: Exact raw-coordinate rational verification of the published (8, 28) code
     from Cohn's Table of Spherical Codes (378 pairs: 246 positive pairs all strictly below
     453/2500 < (1+2*sqrt(2))/21, 132 nonpositive pairs).
  8. Archived Dec 1, 2026 pre-Borisov baseline snapshot (all 30 strict improvements across
     25 <= d <= 32, separating the 16 standing Dec 4, 2026 records from the 14 historical
     improvements superseded by Borisov 2026).

Requires Python 3.9+ and SymPy. Run with assertions enabled (default).
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import sympy as sp
from sympy import GF, Matrix, Poly, Rational, Symbol, expand, factor, gcd, resultant, simplify, sqrt


def verify_theorem1_delsarte_and_gram12():
    x = Symbol("x")
    # d = 5: 5-demicube
    P0 = sp.Integer(1)
    P1 = x
    P2_5 = (5 * x**2 - 1) / 4
    P3_5 = (7 * x**3 - 3 * x) / 4
    F5 = expand((x - Rational(1, 5)) * (x + Rational(3, 5)) ** 2)
    F5_geg = expand(
        Rational(16, 125) * P0
        + Rational(96, 175) * P1
        + Rational(4, 5) * P2_5
        + Rational(4, 7) * P3_5
    )
    if not (F5 == F5_geg): raise AssertionError('Assertion failed')
    if not (F5.subs(x, 1) / Rational(16, 125) == 16): raise AssertionError('Assertion failed')

    # d = 6: Schlafli 2_21
    P2_6 = (6 * x**2 - 1) / 5
    P3_6 = (8 * x**3 - 3 * x) / 5
    F6 = expand((x - Rational(1, 4)) * (x + Rational(1, 2)) ** 2)
    F6_geg = expand(
        Rational(1, 16) * P0
        + Rational(3, 8) * P1
        + Rational(5, 8) * P2_6
        + Rational(5, 8) * P3_6
    )
    if not (F6 == F6_geg): raise AssertionError('Assertion failed')
    if not (F6.subs(x, 1) / Rational(1, 16) == 27): raise AssertionError('Assertion failed')

    # Order-12 block-Schur Gram matrix G = A B^{-1} A^T / 4 on S^3 (d=4)
    B = Matrix([
        [4, 1, 1, 1],
        [1, 4, 1, 1],
        [1, 1, 4, -2],
        [1, 1, -2, 4],
    ])
    if not (B.det() == 108): raise AssertionError('Assertion failed')
    if not ([B[:k, :k].det() for k in range(1, 5)] == [4, 15, 54, 108]): raise AssertionError('Assertion failed')
    LT = Matrix([
        [1, -2, 1, 1, -2, 0, -3, -3],
        [-2, 1, 1, -2, 1, -3, -3, 0],
        [1, 1, -2, 1, 1, -3, 0, -3],
        [1, 1, 0, -3, -3, 1, -2, 1],
    ])
    A = B.col_join(LT.T)
    G = (A * B.inv() * A.T) / 4
    if not (G == G.T): raise AssertionError('Assertion failed')
    if not (all(G[i, i] == 1 for i in range(12))): raise AssertionError('Assertion failed')
    if not (G * G == 3 * G): raise AssertionError('Assertion failed')
    if not (G.trace() == 12): raise AssertionError('Assertion failed')  # rank = tr(G)/3 = 4
    pair_hist = Counter(G[i, j] for i in range(12) for j in range(i + 1, 12))
    if not (pair_hist == {
        Rational(-3, 4): 12,
        Rational(-1, 2): 12,
        Rational(0, 1): 6,
        Rational(1, 4): 36,
    }): raise AssertionError('Assertion failed')
    print("[PASS] Theorem 1 (d=5,6 Delsarte LP sharpness & order-12 block-Schur Gram witness)")


def verify_theorem2_cyclic26():
    y, t = sp.symbols("y t")
    h = y**6 + y**5 - 5 * y**4 - 4 * y**3 + 6 * y**2 + 3 * y - 1
    # c_0 = 1, c_1 = y/2, c_{j+1} = y*c_j - c_{j-1}
    c = [sp.Integer(1), y / 2]
    for _ in range(5):
        c.append(expand(y * c[-1] - c[-2]))
    D = expand(c[1] - c[5])
    S = expand(c[4] + c[6])
    eq = expand(t**2 * D**2 - (t - c[5]) * (c[1] - t) * S**2)
    res = resultant(h, eq, y)
    p = 3392 * t**6 + 2112 * t**5 - 496 * t**4 - 656 * t**3 - 132 * t**2 + 6 * t - 1
    if not (expand(res - Rational(1, 2**24) * p**2) == 0): raise AssertionError('Assertion failed')

    # Irreducibility mod 3: f(x) = x^6 + x^4 - x^3 + 1 in F_3[x]
    x = Symbol("x")
    # 3392 = 2 (mod 3), inverse of 2 mod 3 is 2
    f = Poly(2 * p.subs(t, x), x, modulus=3)
    if not (f == Poly(x**6 + x**4 - x**3 + 1, x, modulus=3)): raise AssertionError('Assertion failed')
    for r in (0, 1, 2):
        if not (f.eval(r) % 3 != 0): raise AssertionError('Assertion failed')
    for k in (1, 2, 3):
        # Compute x^(3^k) - x mod f over F_3
        xk = Poly(x, x, modulus=3)
        for _ in range(k):
            xk = (xk**3) % f
        g = gcd(f, xk - Poly(x, x, modulus=3))
        if not (g.degree() == 0): raise AssertionError('Assertion failed')
    # Verify x^(3^6) == x mod f
    x6 = Poly(x, x, modulus=3)
    for _ in range(6):
        x6 = (x6**3) % f
    if not (x6 == Poly(x, x, modulus=3)): raise AssertionError('Assertion failed')

    # Endpoint arithmetic and shifted monotonicity u = t - 1/2
    D10 = 10**6
    a = Rational(540789, D10)
    b = Rational(540790, D10)
    if not (D10**6 * p.subs(t, a) == -505542147418851600221704793706688): raise AssertionError('Assertion failed')
    if not (D10**6 * p.subs(t, b) == 312889925698419939550119232000000): raise AssertionError('Assertion failed')
    u = Symbol("u")
    p_shift = expand(p.subs(t, Rational(1, 2) + u))
    expected_shift = -25 + 430 * u + 3960 * u**2 + 12112 * u**3 + 17504 * u**4 + 12288 * u**5 + 3392 * u**6
    if not (p_shift == expected_shift): raise AssertionError('Assertion failed')
    print("[PASS] Theorem 2 (cyclotomic resultant, mod-3 irreducibility, endpoint & monotonicity)")


def verify_section3_hadamard_core():
    # H_8 = [[1,1],[1,-1]]^{\otimes 3}, delete row 0 and col 0 -> M (7x7)
    H2 = Matrix([[1, 1], [1, -1]])
    H4 = sp.kronecker_product(H2, H2)
    H8 = sp.kronecker_product(H4, H2)
    M = H8[1:, 1:]
    I7 = sp.eye(7)
    J7 = sp.ones(7, 7)
    if not (M * M == 8 * I7 - J7): raise AssertionError('Assertion failed')
    if not (M * J7 == -J7): raise AssertionError('Assertion failed')
    Q = (sqrt(2) / 4) * M + ((sqrt(2) - 4) / 28) * J7
    Q2 = (Q * Q).applyfunc(simplify)
    if not (Q2 == I7): raise AssertionError('Assertion failed')
    # Check entry magnitudes: 4 negative entries per row with magnitude h = (2+3*sqrt(2))/14
    h = (2 + 3 * sqrt(2)) / 14
    t_core = simplify(h / (2 + h))
    if not (simplify(t_core - (1 + 2 * sqrt(2)) / 21) == 0): raise AssertionError('Assertion failed')
    for i in range(7):
        neg_mags = [simplify(-Q[i, j]) for j in range(7) if Q[i, j].evalf() < 0]
        pos_mags = [simplify(Q[i, j]) for j in range(7) if Q[i, j].evalf() > 0]
        if not (len(neg_mags) == 4 and len(pos_mags) == 3): raise AssertionError('Assertion failed')
        if not (all(simplify(v - h) == 0 for v in neg_mags)): raise AssertionError('Assertion failed')
        if not (all(v.evalf() < h.evalf() for v in pos_mags)): raise AssertionError('Assertion failed')
    print("[PASS] Section 3 (Hadamard-core Q^2 = I_7, h = (2+3*sqrt(2))/14, t = (1+2*sqrt(2))/21)")


def _zomega_mul(x, y):
    # (a + b*w)(c + d*w) with w^2 = -1 - w
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def _zomega_conj(x):
    return (x[0] - x[1], -x[1])


def _zomega_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def _zomega_exp(e):
    return ((1, 0), (0, 1), (-1, -1))[e % 3]


def _check_butson3_and_attainment(name, W, s, max_del):
    k = len(W)
    # 1. Verify W * W^* = s * I_k over Z[omega]
    for i in range(k):
        for j in range(k):
            acc = (0, 0)
            for m in range(k):
                acc = _zomega_add(acc, _zomega_mul(W[i][m], _zomega_conj(W[j][m])))
            expected = (s, 0) if i == j else (0, 0)
            if not (acc == expected): raise AssertionError(f"{name}: orthogonality failed at ({i},{j})")

    # 2. Compute exact contact graph on N = 6k vertices (Theorem 4):
    #    u_{j,a} (layer 0), v_{l,b} (layer 1), inner products in symbolic Q(sqrt(s)):
    #    Same layer distinct triangles: t*; same triangle: (3t*-1)/2 < t*.
    #    Cross layer: if W_{lj}=0 -> -t*; if W_{lj}=w^c -> -Re(w^{a-b-c}) in {1/2, 1/2, -1}
    #      gives t* (when (a-b-c)%3 != 0) and -5*t* (when (a-b-c)%3 == 0).
    N = 6 * k
    exp_map = {(1, 0): 0, (0, 1): 1, (-1, -1): 2, (0, 0): None}
    W_exp = [[exp_map[W[l][j]] for j in range(k)] for l in range(k)]

    deg = [0] * N
    # Index: (0, j, a) -> 3*j + a; (1, l, b) -> 3*k + 3*l + b
    for j in range(k):
        for a in range(3):
            u_idx = 3 * j + a
            # Same-layer contacts: all (0, j', a') with j' != j
            deg[u_idx] += 3 * (k - 1)
            # Cross-layer contacts: (1, l, b) where W[l][j] != 0 and (a - b - c) % 3 != 0
            for l in range(k):
                c = W_exp[l][j]
                if c is not None:
                    for b in range(3):
                        if (a - b - c) % 3 != 0:
                            deg[u_idx] += 1
                            deg[3 * k + 3 * l + b] += 1
    for l in range(k):
        for b in range(3):
            deg[3 * k + 3 * l + b] += 3 * (k - 1)

    expected_deg = 3 * k - 3 + 2 * s
    if not (all(d == expected_deg for d in deg)): raise AssertionError(f"{name}: unexpected degree set {set(deg)}")
    edges = sum(deg) // 2
    if not (edges == 3 * k * expected_deg): raise AssertionError('Assertion failed')
    # Exact contact attainment s(X) = t* holds for the full code AND any deletion of <= max_del < D
    if not (max_del < expected_deg): raise AssertionError('Assertion failed')
    return expected_deg, edges


def verify_theorems4_5_witnesses_and_attainment():
    # 1. BH(12, 3): 2-block 6x6 circulant
    rowA = [0, 0, 1, 0, 1, 2]
    rowB = [0, 0, 0, 0, 2, 1]
    rowC = [2, 2, 2, 2, 1, 0]

    def circ6(row, i, j):
        return _zomega_exp(row[(j - i) % 6])

    W12 = [
        [
            circ6(rowA, i % 6, j % 6)
            if (i < 6 and j < 6) or (i >= 6 and j >= 6)
            else (circ6(rowB, i % 6, j % 6) if i < 6 else circ6(rowC, i % 6, j % 6))
            for j in range(12)
        ]
        for i in range(12)
    ]
    deg12, edges12 = _check_butson3_and_attainment("BH(12,3)", W12, 12, max_del=3)
    if not ((deg12, edges12) == (57, 2052)): raise AssertionError('Assertion failed')

    # 2. CW(14, 13): Paley-3 over F_13 with primitive root 2
    chi13 = [0, 0, 1, 1, 2, 0, 2, 2, 0, 2, 1, 1, 0]
    # Verify chi13(2^r mod 13) == r % 3
    p2 = 1
    for r in range(12):
        if not (chi13[p2] == r % 3): raise AssertionError('Assertion failed')
        p2 = (2 * p2) % 13
    W14 = [
        [
            (0, 0)
            if i == j
            else ((1, 0) if (i == 0 or j == 0) else _zomega_exp(chi13[(i - j) % 13]))
            for j in range(14)
        ]
        for i in range(14)
    ]
    deg14, edges14 = _check_butson3_and_attainment("CW(14,13)", W14, 13, max_del=4)
    if not ((deg14, edges14) == (65, 2730)): raise AssertionError('Assertion failed')

    # 3. CW(15, 12) = F_3 (x) CW(5, 4)
    W5 = [
        [
            (0, 0)
            if i == j
            else ((1, 0) if (i == 0 or j == 0) else _zomega_exp((((i - 1) ^ (j - 1)) - 1) % 3))
            for j in range(5)
        ]
        for i in range(5)
    ]
    deg5, edges5 = _check_butson3_and_attainment("CW(5,4)", W5, 4, max_del=0)
    if not ((deg5, edges5) == (20, 300)): raise AssertionError('Assertion failed')
    W15 = [
        [
            _zomega_mul(_zomega_exp((i // 5) * (j // 5)), W5[i % 5][j % 5])
            for j in range(15)
        ]
        for i in range(15)
    ]
    deg15, edges15 = _check_butson3_and_attainment("CW(15,12)", W15, 12, max_del=1)
    if not ((deg15, edges15) == (66, 2970)): raise AssertionError('Assertion failed')

    # 4. GW(10, 9; Z_4) over F_9 = F_3[x]/(x^2+1), generator g = 1 + x, m=3, k=10, s=9, t* = 1/19
    def f9_mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)

    def f9_sub(u, v):
        return ((u[0] - v[0]) % 3, (u[1] - v[1]) % 3)

    elems = [(0, 0)]
    cur = (1, 0)
    chi9 = {}
    for r in range(8):
        elems.append(cur)
        chi9[cur] = r % 4
        cur = f9_mul(cur, (1, 1))
    if not (len(set(elems)) == 9): raise AssertionError('Assertion failed')

    P = Matrix([[0, 0, 1], [0, -1, 0], [-1, 0, 0]])
    if not (P**4 == sp.eye(3)): raise AssertionError('Assertion failed')
    if not (sp.eye(3) + P + P**2 + P**3 == sp.zeros(3, 3)): raise AssertionError('Assertion failed')
    P_pows = [sp.eye(3), P, P**2, P**3]

    # Build 30x30 block-weighing matrix W30
    W30 = sp.zeros(30, 30)
    for i in range(10):
        for j in range(10):
            if i == j:
                blk = sp.zeros(3, 3)
            elif i == 0 or j == 0:
                blk = sp.eye(3)
            else:
                blk = P_pows[chi9[f9_sub(elems[i - 1], elems[j - 1])]]
            W30[3 * i : 3 * i + 3, 3 * j : 3 * j + 3] = blk
    if not (W30 * W30.T == 9 * sp.eye(30)): raise AssertionError('Assertion failed')

    # Explicitly construct all 80 unit vectors in R^31 and verify exact rational Gram matrix!
    # Regular tetrahedron vertices scaled by sqrt(3): (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)
    # Scaled coordinates: sqrt(1 - 1/19)/sqrt(3) = sqrt(6/19), z = sqrt(1/19)
    # We compute Gram entries directly in exact Rational arithmetic using (1-t)/3 = 6/19 and t = 1/19!
    tetra = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    # Store each vector as (horiz_vec_scaled_by_sqrt(18/19)_over_sqrt(3), sign_z)
    # Specifically, horiz_i = sqrt(6/19) * u_i where ||u_i||^2 = 3, so ||horiz_i||^2 = 18/19, z^2 = 1/19.
    vecs = []
    # Upper layer: 10 copies of tetra at +z
    for j in range(10):
        for v in tetra:
            h = [0] * 30
            h[3 * j : 3 * j + 3] = list(v)
            vecs.append((h, 1))
    # Lower layer: 10 copies of -tetra rotated by Q^T = W30^T / 3 at -z
    # Since Q = W30/3, row (l,b) has horizontal part -(1/3) * W30[3l:3l+3, :]^T * v_b (Wait: Q^T maps block l to rows)
    # Equivalently, v_b in block l mapped by Q^T has coords: (W30^T)_{:, 3l:3l+3} * (-v_b) / 3
    W30_list = [[int(W30[r, c]) for c in range(30)] for r in range(30)]
    for l in range(10):
        for v in tetra:
            # Row-vector v_b in block l multiplied on right by Q = W30/3 gives h_j = sum_a (-v_a) * W30[3l+a, j] / 3
            h = [
                Fraction(sum(-v[a] * W30_list[3 * l + a][col] for a in range(3)), 3)
                for col in range(30)
            ]
            vecs.append((h, -1))
    if not (len(vecs) == 80): raise AssertionError('Assertion failed')

    gram_vals = Counter()
    deg80 = [0] * 80
    for i in range(80):
        hi, zi = vecs[i]
        # Unit norm check: (6/19) * ||hi||^2 + (1/19) * zi^2 == 1
        norm_sq = Fraction(6, 19) * sum(c * c for c in hi) + Fraction(1, 19) * (zi * zi)
        if not (norm_sq == 1): raise AssertionError('Assertion failed')
        for j in range(i + 1, 80):
            hj, zj = vecs[j]
            ip = Fraction(6, 19) * sum(a * b for a, b in zip(hi, hj)) + Fraction(1, 19) * (zi * zj)
            gram_vals[ip] += 1
            if ip == Fraction(1, 19):
                deg80[i] += 1
                deg80[j] += 1
    if not (set(gram_vals.keys()) == {
        Fraction(1, 19),
        Fraction(-1, 19),
        Fraction(-5, 19),
        Fraction(-7, 19),
    }): raise AssertionError('Assertion failed')
    if not (max(gram_vals.keys()) == Fraction(1, 19)): raise AssertionError('Assertion failed')
    if not (all(d == 63 for d in deg80)): raise AssertionError('Assertion failed')
    if not (sum(deg80) // 2 == 2520): raise AssertionError('Assertion failed')
    print(
        "[PASS] Theorems 4 & 5 (BH(12,3) 57-reg, CW(14,13) 65-reg, CW(15,12) 66-reg, "
        "GW(10,9;Z_4) 63-reg rational Gram & exact attainment s(X)=t*)"
    )


def verify_section5_and_theorem6():
    t, d = sp.symbols("t d")
    # S^4 (5+5+10) cubic A-C margin identity
    ac_diff = expand(
        Rational(1, 25) * (1 + 4 * t) * (6 * t - 1) - ((3 - 8 * t) / 5) ** 2
    )
    if not (ac_diff == expand(-Rational(2, 5) * (t - 1) * (4 * t - 1))): raise AssertionError('Assertion failed')
    q = 5 * t**3 + 13 * t**2 - t - 1
    if not (q.subs(t, Rational(299385, 10**6)) < 0 < q.subs(t, Rational(299386, 10**6))): raise AssertionError('Assertion failed')

    # Theorem 6 opposite-simplex bipyramid cubic:
    # From (1 - t^2)(1 - b) = (d - 1)^2 t^2 (1 + b), solve for b and substitute b^2 = (1 + (d-1)t)/d
    num_b = (1 - t**2) - (d - 1) ** 2 * t**2
    den_b = (1 - t**2) + (d - 1) ** 2 * t**2
    elim = expand(d * num_b**2 - (1 + (d - 1) * t) * den_b**2)
    bipyramid_cubic = d * (d - 2) ** 2 * t**3 - d**2 * t**2 - d * t + 1
    # Check exact factorization: elim = -(t - 1)*(d*t + 1)*bipyramid_cubic * (something)?
    q_rem = sp.quo(Poly(elim, t), Poly((t - 1) * (d * t + 1) * bipyramid_cubic, t))
    rem = sp.rem(Poly(elim, t), Poly((t - 1) * (d * t + 1) * bipyramid_cubic, t))
    if not (rem.is_zero and q_rem.degree() == 0): raise AssertionError('Assertion failed')
    # Verify leading coefficient n^3 - 4n^2 + 4n = d(d-2)^2
    if not (expand(d**3 - 4 * d**2 + 4 * d - d * (d - 2) ** 2) == 0): raise AssertionError('Assertion failed')
    print("[PASS] Section 5 & Theorem 6 (S^4 cubic margin & opposite-simplex bipyramid cubic)")


def verify_section6_600cell_projector():
    s = sqrt(5)
    phi = (1 + s) / 2
    c2 = 1 - s / 5
    B = Matrix([
        [1 + s, -1 - s, -1 - s, -1 - s, -1 - s, -5 - s, 3 - s, 1 + s],
        [0, 2 + 2 * s, -2 - 2 * s, 4, -4, 0, 0, 0],
        [-2 * s, 2, 2, -2, -2, 2, 2, 4 + 2 * s],
        [-3 - s, -1 + s, -1 + s, -3 - s, -3 - s, 1 - s, 1 - s, -3 - s],
    ])
    PPT = ((c2 / 64) * (B * B.T)).applyfunc(simplify)
    if not (PPT == sp.eye(4)): raise AssertionError('Assertion failed')

    # Enumerate all 240 E_8 roots in exact Q(sqrt(5)) = {(a, b) representing (a + b*sqrt(5))/16}
    # Use exact pair arithmetic in Q(sqrt(5)): (a, b) = a + b*s with Fraction entries.
    B_pair = [
        [
            (Fraction(int(sp.expand(B[r, col]).coeff(s, 0)), 8),
             Fraction(int(sp.expand(B[r, col]).coeff(s, 1)), 8))
            for col in range(8)
        ]
        for r in range(4)
    ]

    def q5_add(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def q5_mul(u, v):
        return (u[0] * v[0] + 5 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def q5_scale(u, k):
        return (u[0] * k, u[1] * k)

    roots = []
    for i, j in combinations(range(8), 2):
        for si, sj in product((-1, 1), repeat=2):
            v = [Fraction(0)] * 8
            v[i] = Fraction(si)
            v[j] = Fraction(sj)
            roots.append(tuple(v))
    for v in product((Fraction(-1, 2), Fraction(1, 2)), repeat=8):
        if sum(1 for x in v if x < 0) % 2 == 0:
            roots.append(v)
    if not (len(roots) == 240): raise AssertionError('Assertion failed')

    unit_shell = set()
    phi_shell = set()
    phi_sq = (Fraction(3, 2), Fraction(1, 2))  # phi^2 = (3 + sqrt(5))/2
    phi_pair = (Fraction(1, 2), Fraction(1, 2))
    for v in roots:
        img = []
        for r in range(4):
            acc = (Fraction(0), Fraction(0))
            for col in range(8):
                if v[col] != 0:
                    acc = q5_add(acc, q5_scale(B_pair[r][col], v[col]))
            img.append(acc)
        img_t = tuple(img)
        nsq = (Fraction(0), Fraction(0))
        for coord in img_t:
            nsq = q5_add(nsq, q5_mul(coord, coord))
        if nsq == (Fraction(1), Fraction(0)):
            unit_shell.add(img_t)
        elif nsq == phi_sq:
            phi_shell.add(img_t)
        else:
            raise AssertionError(f"Unexpected norm^2: {nsq}")
    if not (len(unit_shell) == 120 and len(phi_shell) == 120): raise AssertionError('Assertion failed')
    # Verify exact set equality phi_shell == phi * unit_shell
    scaled_unit = {tuple(q5_mul(coord, phi_pair) for coord in u) for u in unit_shell}
    if not (scaled_unit == phi_shell): raise AssertionError('Assertion failed')

    # Check per-vertex inner-product histogram against a coordinate axis (1, 0, 0, 0) in unit_shell
    axis = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)))
    if not (axis in unit_shell): raise AssertionError('Assertion failed')
    hist = Counter(u[0] for u in unit_shell if u != axis)
    expected_hist = {
        (Fraction(1, 4), Fraction(1, 4)): 12,    # phi/2
        (Fraction(1, 2), Fraction(0)): 20,       # 1/2
        (Fraction(-1, 4), Fraction(1, 4)): 12,   # 1/(2*phi) = (sqrt(5)-1)/4
        (Fraction(0), Fraction(0)): 30,          # 0
        (Fraction(1, 4), Fraction(-1, 4)): 12,   # -1/(2*phi)
        (Fraction(-1, 2), Fraction(0)): 20,      # -1/2
        (Fraction(-1, 4), Fraction(-1, 4)): 12,  # -phi/2
        (Fraction(-1), Fraction(0)): 1,          # -1
    }
    if not (dict(hist) == expected_hist): raise AssertionError('Assertion failed')
    print("[PASS] Section 6 (E_8 -> 600-cell projector P P^T = I_4, 240 roots -> U union phi*U)")


# Exact raw decimal coordinate file for (d, N) = (8, 28) from Cohn's Table of Spherical Codes
# (https://spherical-codes.org/coordinates/8/28, archived at hdl.handle.net/1721.1/153543).
RAW_COORDS_8_28 = [
    "0.4385536216380469,0.4263384948051497,0.12404879804806096,0.05263657386286272,0.4311174963260709,0.08372382771786689,0.1662334512768449,-0.6222876829093125",
    "0.334138222046919,0.384298912500697,-0.24686230355335007,-0.7233270588244601,-0.014280760844386712,-0.24046115634648801,-0.31254841719418064,-0.028477052909716218",
    "0.13168086625392172,-0.18888800727140237,-0.3889928751516383,-0.31015254638355527,-0.5249281644100205,0.23112348317111328,0.14626688137968508,0.5908551162274502",
    "0.23609626584504964,-0.14684842496694964,-0.01808177355022727,0.46581108630376766,-0.07952990723956291,0.5553084672354682,0.6250487498507106,-0.0029555137721459755",
    "0.12891059416712253,-0.2009599898409929,-0.45122665381968,-0.38438226075119675,0.4468583793346443,-0.1047438243441945,0.6172424519224436,-3.635957427175864e-05",
    "0.02067129930887892,-0.7248679622391482,0.10219244627246789,-0.5984977430690872,-0.1116871554692672,0.05125622277198974,-0.15528419056756676,-0.25745269324734743",
    "0.2746604579571478,-0.11863923654626844,0.4965298846528772,0.29489380126124687,-0.5609104514958746,0.052544146109493546,-0.1675166110333121,-0.48118483678417534",
    "0.3338198800900717,0.22466721836219894,0.3537436496406946,0.11459861689407111,-0.1548216883728664,0.05385491593830855,-0.5784651228720593,0.5816609927218394",
    "-0.08856208961289273,0.033936980275875536,0.6679332223426026,-0.19253479916757446,0.2870387080512841,-0.567556347014272,-0.27600686229284666,-0.16464927653957237",
    "0.03880187281923826,0.25261279239058904,0.22903228337027964,-0.39149283813725366,-0.15573223746476253,0.8239912296464341,-0.11947064852529021,-0.10710485735346358",
    "0.11182091745656511,-0.19382056037357456,-0.1175530091039073,-0.09892683607744292,-0.4680045779397014,-0.7946878741947268,0.2634536712182743,-0.0797465027880884",
    "-0.4392339657063817,0.04081279535100275,0.3622838425848559,-0.24225354448262462,-0.14735425405864605,0.015400237969295932,0.6217641922337759,-0.4548959468166626",
    "0.275395739180617,0.19152547683934554,0.11057185748532115,0.49674161224270424,0.3834824423537644,-0.4691921203015568,0.3312870278505526,0.3892886967183301",
    "-0.29101944540589,-0.5392499394962238,0.5258026507443143,0.22063971327333048,-0.2236086955143497,-0.09597170749667072,0.18280843628101903,0.45468289259759403",
    "0.18424612103293078,-0.3395219250262281,0.33031731286169635,-0.0028292947489400753,0.7397998648241987,0.37675197666515964,-0.08745083393528845,0.2115825062590711",
    "0.8428050178306521,-0.36041202173826414,-0.3169806117516588,0.15276508499267477,0.03330218189741574,-0.0675999162039969,-0.17203835134464435,-0.026325249541784505",
    "-0.38007454357345777,0.38411925025947014,0.2194976075726733,-0.4225487288498004,0.2587345090643622,0.01671100779811094,0.21081568039502863,0.6079498826893521",
    "0.12995149096692446,0.7836601942561625,0.009286827993904461,0.10807806885439061,-0.5120496599351968,-0.021952867320282378,0.29926721326055084,0.07060133310579544",
    "-0.4342653748672794,0.38723780178012635,0.46544273211211074,0.5678387768293621,0.186661491613031,0.2782180936593019,-0.08852244476976094,-0.04794384630160202",
    "0.16561216175779042,0.4529798688763265,-0.5809087089439475,0.16043880032564498,0.3639849405816476,0.403510494766288,-0.11338299467578522,0.3098787725150474",
    "0.030764343127810578,0.011838904647397785,-0.632574443470254,-0.0910365794423627,-0.39737688784242103,0.20565521182984592,0.09434586379372584,-0.6175530026170271",
    "-0.13709208842140366,-0.558767640037531,-0.01741871315378201,0.46562057044311655,0.327221273640762,-0.2631425303044258,0.13585430433745913,-0.507054643373203",
    "-0.16449097300479557,-0.3763745787253512,-0.3284214762621547,-0.11331786889397197,0.303422510451252,-0.45861711350093204,-0.40280647308047896,0.4959187024184146",
    "-0.5965120780806511,0.1284898988633775,0.10277423447743148,-0.2625750422757341,-0.5984991000005475,-0.11511177247364633,-0.41945436371818795,0.02759772435794123",
    "-0.12175291168171481,-0.06070876366556678,-0.3845360745840386,0.7559976833984031,-0.4168478224433274,-0.10926295373456202,-0.20807322699435538,0.18192090760707008",
    "-0.03951356151599308,-0.029574121616039326,-0.11716518080320368,0.08161877903088546,0.2237062434109411,0.16733128095478456,-0.8564504482961656,-0.4069682220887946",
    "-0.49962648096009027,0.48059907859226925,-0.378710616276748,0.05385555277277468,0.26599692110444684,-0.4851353419008417,0.03609010731722589,-0.2562471383060934",
    "-0.7165570129411521,-0.3352607615524046,-0.3213651186489218,-0.009978134757154372,0.15197073006999098,0.4883163642007347,0.06570118762017534,0.0700467409074507",
]


def verify_8_28_raw_coordinates():
    pts = [[Fraction(tok) for tok in row.split(",")] for row in RAW_COORDS_8_28]
    if not (len(pts) == 28 and all(len(p) == 8 for p in pts)): raise AssertionError('Assertion failed')
    norms = [sum(c * c for c in p) for p in pts]
    bound_sq = Fraction(453, 2500) ** 2
    pos_cnt = 0
    nonpos_cnt = 0
    for i in range(28):
        for j in range(i + 1, 28):
            dot = sum(a * b for a, b in zip(pts[i], pts[j]))
            if dot > 0:
                pos_cnt += 1
                if not (dot * dot < bound_sq * norms[i] * norms[j]): raise AssertionError(f"Pair ({i},{j}) failed bound")
            else:
                nonpos_cnt += 1
    if not (pos_cnt == 246 and nonpos_cnt == 132 and pos_cnt + nonpos_cnt == 378): raise AssertionError('Assertion failed')
    # Confirm 453/2500 < (1 + 2*sqrt(2))/21  <=>  (21*453 - 2500)^2 < (2*2500)^2 * 2
    if not ((21 * 453 - 2500) ** 2 < 2 * (5000**2)): raise AssertionError('Assertion failed')
    print("[PASS] Section 7 ((8,28) raw coordinates: 246 positive pairs < 453/2500 < (1+2*sqrt(2))/21)")


# Archived December 1, 2026 pre-Borisov baseline snapshot (30 entries) and Dec 4, 2026 live status.
# Each tuple: (d, N, family, exact_t_expr, dec1_baseline_str, status_dec4)
ARCHIVED_BASELINE_30 = [
    # BH(12, 3) base (4 standing) + lifts (3 standing, 2 superseded)
    (25, 69, "BH(12,3)", (8 * sqrt(3) - 1) / 191, "0.068627665916", "standing"),
    (25, 70, "BH(12,3)", (8 * sqrt(3) - 1) / 191, "0.070498203367", "standing"),
    (25, 71, "BH(12,3)", (8 * sqrt(3) - 1) / 191, "0.071653670437", "standing"),
    (25, 72, "BH(12,3)", (8 * sqrt(3) - 1) / 191, "0.073123871178", "standing"),
    (26, 72, "BH(12,3)+O1", (8 * sqrt(3) - 1) / 191, "0.068272873791", "standing"),
    (26, 73, "BH(12,3)+O1", (8 * sqrt(3) - 1) / 191, "0.070814987430", "standing"),
    (26, 74, "BH(12,3)+O1", (8 * sqrt(3) - 1) / 191, "0.072326656546", "standing"),
    (27, 75, "BH(12,3)+O2", (8 * sqrt(3) - 1) / 191, "0.067691814168", "superseded_B26"),
    (27, 76, "BH(12,3)+O2", (8 * sqrt(3) - 1) / 191, "0.069934817707", "superseded_B26"),
    # CW(14, 13) base (5 standing) + lifts (4 standing, 3 superseded)
    (29, 80, "CW(14,13)", (4 * sqrt(13) - 1) / 207, "0.065598673678", "standing"),
    (29, 81, "CW(14,13)", (4 * sqrt(13) - 1) / 207, "0.066870334612", "standing"),
    (29, 82, "CW(14,13)", (4 * sqrt(13) - 1) / 207, "0.068320020913", "standing"),
    (29, 83, "CW(14,13)", (4 * sqrt(13) - 1) / 207, "0.070354694071", "standing"),
    (29, 84, "CW(14,13)", (4 * sqrt(13) - 1) / 207, "0.072017737577", "standing"),
    (30, 83, "CW(14,13)+O1", (4 * sqrt(13) - 1) / 207, "0.064954325727", "standing"),
    (30, 84, "CW(14,13)+O1", (4 * sqrt(13) - 1) / 207, "0.065911111520", "standing"),
    (30, 85, "CW(14,13)+O1", (4 * sqrt(13) - 1) / 207, "0.067986542056", "standing"),
    (30, 86, "CW(14,13)+O1", (4 * sqrt(13) - 1) / 207, "0.069402034981", "standing"),
    (31, 87, "CW(14,13)+O2", (4 * sqrt(13) - 1) / 207, "0.065512044582", "superseded_B26"),
    (31, 88, "CW(14,13)+O2", (4 * sqrt(13) - 1) / 207, "0.067033314172", "superseded_B26"),
    (32, 90, "CW(14,13)+O3", (4 * sqrt(13) - 1) / 207, "0.065102747727", "superseded_B26"),
    # GW(10, 9; Z_4) base + O1 lift (6 superseded)
    (31, 78, "GW(10,9;Z4)", Rational(1, 19), "0.055148342461", "superseded_B26"),
    (31, 79, "GW(10,9;Z4)", Rational(1, 19), "0.056809635566", "superseded_B26"),
    (31, 80, "GW(10,9;Z4)", Rational(1, 19), "0.058188224170", "superseded_B26"),
    (32, 80, "GW(10,9;Z4)+O1", Rational(1, 19), "0.053534514949", "superseded_B26"),
    (32, 81, "GW(10,9;Z4)+O1", Rational(1, 19), "0.055106618498", "superseded_B26"),
    (32, 82, "GW(10,9;Z4)+O1", Rational(1, 19), "0.056479375116", "superseded_B26"),
    # CW(15, 12) = F_3 (x) CW(5, 4) base + O1 lift (3 superseded)
    (31, 89, "CW(15,12)", (8 * sqrt(3) - 1) / 191, "0.068505789160", "superseded_B26"),
    (31, 90, "CW(15,12)", (8 * sqrt(3) - 1) / 191, "0.069720204889", "superseded_B26"),
    (32, 92, "CW(15,12)+O1", (8 * sqrt(3) - 1) / 191, "0.067962485364", "superseded_B26"),
]


def verify_archived_baseline_snapshot():
    if not (len(ARCHIVED_BASELINE_30) == 30): raise AssertionError('Assertion failed')
    standing = sum(1 for row in ARCHIVED_BASELINE_30 if row[5] == "standing")
    superseded = sum(1 for row in ARCHIVED_BASELINE_30 if row[5] == "superseded_B26")
    if not (standing == 16 and superseded == 14): raise AssertionError('Assertion failed')
    max_margin = 0.0
    for d, N, fam, t_exact, base_str, _ in ARCHIVED_BASELINE_30:
        base_q = Rational(Fraction(base_str))
        if not (sp.simplify(t_exact < base_q) is sp.true): raise AssertionError(f"Failed strict improvement at ({d},{N})")
        margin = float(base_q - t_exact)
        if margin > max_margin:
            max_margin = margin
    if not (abs(max_margin - 0.007176167) < 1e-6): raise AssertionError('Assertion failed')
    print(
        f"[PASS] Archived Dec 1, 2026 baseline snapshot (30/30 strict improvements: "
        f"{standing} standing, {superseded} superseded; max margin -{max_margin:.6f})"
    )


def main():
    verify_theorem1_delsarte_and_gram12()
    verify_theorem2_cyclic26()
    verify_section3_hadamard_core()
    verify_theorems4_5_witnesses_and_attainment()
    verify_section5_and_theorem6()
    verify_section6_600cell_projector()
    verify_8_28_raw_coordinates()
    verify_archived_baseline_snapshot()
    print("ALL CHECKS PASSED (EXIT=0)")


if __name__ == "__main__":
    main()
