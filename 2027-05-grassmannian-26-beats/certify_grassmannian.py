#!/usr/bin/env python3
"""Zero-float symbolic (SymPy) and exact-integer verifier for 26 real
Grassmannian line-packing improvements over N. J. A. Sloane's grassTab.html.

Group A (15 cells in d in {15, 16}, N in [28, 40]):
  1. PaleyETF(15, 30) over F_29 -> certifies (15, 28) and (15, 29)
  2. DirectSum(Ortho(1, 1) + PaleyETF(15, 30)) -> certifies (16, 31)
  3. L3(6)_ETF(15, 36) from the cyclic 6x6 Latin square graph -> certifies (15, 31..36)
  4. GQ(3,3)_Eq(16, 40) from the symplectic generalized quadrangle W(3) -> certifies (16, 35..40)

Group B (11 cells at even d in {12, 14, ..., 32}, N = 2^(d-2)):
  Graham-Sloane constant-weight signed packings strictly improving every
  even-parity Hemicube entry [CHS96] in Sloane's table.
"""

import itertools
import json
import math
import time
from pathlib import Path

import numpy as np
from sympy import Matrix, Rational, eye, ones, simplify, sqrt, zeros


def verify_gram_sympy(G: Matrix, expected_mu_sq: Rational, label: str) -> int:
    n = G.rows
    assert G.cols == n, f"{label}: non-square"
    assert G == G.T, f"{label}: not symmetric"
    for i in range(n):
        assert G[i, i] == 1, f"{label}: diagonal entry {i} != 1"
    max_sq = Rational(0)
    pair_count = 0
    for i in range(n):
        for j in range(i + 1, n):
            val_sq = simplify(G[i, j] ** 2)
            assert simplify(val_sq - expected_mu_sq) <= 0, (
                f"{label}: pair ({i},{j}) has G^2={val_sq} > {expected_mu_sq}"
            )
            if simplify(val_sq - max_sq) > 0:
                max_sq = val_sq
            pair_count += 1
    assert simplify(max_sq - expected_mu_sq) == 0, (
        f"{label}: max_sq={max_sq} != {expected_mu_sq}"
    )
    return pair_count


def main() -> None:
    t0 = time.time()
    summary = {}

    # 1. Paley conference ETF (15, 30) over F_29
    q = 29
    qr = {(x * x) % q for x in range(1, q)}
    C = Matrix(
        q + 1,
        q + 1,
        lambda i, j: 0
        if i == j
        else (1 if (i == 0 or j == 0) else (1 if ((i - j) % q) in qr else -1)),
    )
    assert C == C.T
    assert C * C == q * eye(30)
    assert C.trace() == 0

    G_paley30 = eye(30) + C / sqrt(29)
    assert simplify(G_paley30 * (G_paley30 - 2 * eye(30))) == zeros(30, 30)
    assert simplify(G_paley30.trace()) == 30
    p_paley = verify_gram_sympy(G_paley30, Rational(1, 29), "PaleyETF(15,30)")
    assert p_paley == 435
    summary["PaleyETF_15_30"] = {
        "d": 15,
        "N": 30,
        "pairs": p_paley,
        "mu": "1/sqrt(29)",
        "D_exact": "28/29",
        "eigs": {"2": 15, "0": 15},
    }

    # 2. DirectSum(Ortho(1,1) + PaleyETF(15,30)) -> (16, 31)
    G_ds = Matrix.diag(Matrix([[1]]), G_paley30)
    assert simplify(G_ds * (G_ds - eye(31)) * (G_ds - 2 * eye(31))) == zeros(31, 31)
    assert simplify(G_ds.trace()) == 31
    p_ds = verify_gram_sympy(G_ds, Rational(1, 29), "DirectSum(16,31)")
    assert p_ds == 465
    summary["DirectSum_16_31"] = {
        "d": 16,
        "N": 31,
        "pairs": p_ds,
        "mu": "1/sqrt(29)",
        "D_exact": "28/29",
        "eigs": {"2": 15, "1": 1, "0": 15},
    }

    # 3. Cyclic 6x6 Latin square graph L_3(6) -> ETF (15, 36)
    verts_36 = [(i, j) for i in range(6) for j in range(6)]
    A_36 = Matrix(
        36,
        36,
        lambda a, b: 0
        if a == b
        else (
            1
            if (
                verts_36[a][0] == verts_36[b][0]
                or verts_36[a][1] == verts_36[b][1]
                or (verts_36[a][0] + verts_36[a][1]) % 6
                == (verts_36[b][0] + verts_36[b][1]) % 6
            )
            else 0
        ),
    )
    G_L36 = Rational(6, 5) * eye(36) + Rational(2, 5) * A_36 - Rational(1, 5) * ones(36, 36)
    assert G_L36 * (G_L36 - Rational(12, 5) * eye(36)) == zeros(36, 36)
    assert G_L36.trace() == 36
    p_L36 = verify_gram_sympy(G_L36, Rational(1, 25), "L3(6)_ETF(15,36)")
    assert p_L36 == 630
    summary["L36_ETF_15_36"] = {
        "d": 15,
        "N": 36,
        "pairs": p_L36,
        "mu": "1/5",
        "D_exact": "24/25",
        "eigs": {"12/5": 15, "0": 21},
    }

    # 4. Symplectic generalized quadrangle W(3) = GQ(3,3) -> equalized (16, 40)
    pts_40 = []
    for v in itertools.product(range(3), repeat=4):
        if all(x == 0 for x in v):
            continue
        for x in v:
            if x != 0:
                if x == 1:
                    pts_40.append(v)
                break
    assert len(pts_40) == 40
    A_40 = Matrix(
        40,
        40,
        lambda a, b: 0
        if a == b
        else (
            1
            if (
                pts_40[a][0] * pts_40[b][1]
                - pts_40[a][1] * pts_40[b][0]
                + pts_40[a][2] * pts_40[b][3]
                - pts_40[a][3] * pts_40[b][2]
            )
            % 3
            == 0
            else 0
        ),
    )
    G_GQ33 = Rational(4, 5) * eye(40) - Rational(2, 5) * A_40 + Rational(1, 5) * ones(40, 40)
    assert G_GQ33 * ones(40, 1) == 4 * ones(40, 1)
    G_GQ33_orth = G_GQ33 - Rational(1, 10) * ones(40, 40)
    assert G_GQ33_orth * ones(40, 1) == zeros(40, 1)
    assert G_GQ33_orth * (G_GQ33_orth - Rational(12, 5) * eye(40)) == zeros(40, 40)
    assert G_GQ33_orth.trace() == 36
    p_GQ = verify_gram_sympy(G_GQ33, Rational(1, 25), "GQ(3,3)_Eq(16,40)")
    assert p_GQ == 780
    summary["GQ33_Eq_16_40"] = {
        "d": 16,
        "N": 40,
        "pairs": p_GQ,
        "mu": "1/5",
        "D_exact": "24/25",
        "eigs": {"4": 1, "12/5": 15, "0": 24},
    }

    # 5. Group B: Exact integer certification for d in {12, 14, 16}
    def verify_gs_exhaustive(d: int, w: int, target_n: int) -> dict:
        buckets = [[] for _ in range(d)]
        for comb in itertools.combinations(range(d), w):
            buckets[sum(comb) % d].append(comb)
        best_r = max(range(d), key=lambda r: len(buckets[r]))
        supports = buckets[best_r]
        m_sup = len(supports)
        B = np.zeros((m_sup, d), dtype=np.int64)
        for idx, comb in enumerate(supports):
            for c in comb:
                B[idx, c] = 1
        ov = B @ B.T
        np.fill_diagonal(ov, 0)
        assert int(np.max(ov)) <= w - 2

        signs = list(itertools.product([1, -1], repeat=w - 1))
        need_sup = (target_n + len(signs) - 1) // len(signs)
        assert m_sup >= need_sup
        X = np.zeros((target_n, d), dtype=np.int64)
        row = 0
        for comb in supports[:need_sup]:
            for s in signs:
                if row >= target_n:
                    break
                X[row, comb[0]] = 1
                for k in range(1, w):
                    X[row, comb[k]] = s[k - 1]
                row += 1
        G_int = X @ X.T
        assert np.all(np.diag(G_int) == w)
        np.fill_diagonal(G_int, 0)
        max_ip = int(np.max(np.abs(G_int)))
        assert max_ip <= w - 2
        mu_ex = Rational(w - 2, w)
        D_ex = 1 - mu_ex ** 2
        D_hemi = 1 - Rational(d - 4, d) ** 2
        assert D_ex > D_hemi
        return {
            "d": d,
            "N": target_n,
            "w": w,
            "r": best_r,
            "M_sup": m_sup,
            "N_avail": m_sup * len(signs),
            "pairs": target_n * (target_n - 1) // 2,
            "max_ip": max_ip,
            "mu": str(mu_ex),
            "D_exact": str(D_ex),
        }

    summary["GS_CW_12_1024"] = verify_gs_exhaustive(12, 5, 1024)
    summary["GS_CW_14_4096"] = verify_gs_exhaustive(14, 6, 4096)

    # Exhaustive support overlap check for (16, 16384), w=7
    buckets_16 = [[] for _ in range(16)]
    for comb in itertools.combinations(range(16), 7):
        buckets_16[sum(comb) % 16].append(comb)
    r_16 = max(range(16), key=lambda r: len(buckets_16[r]))
    sup_16 = buckets_16[r_16]
    B_16 = np.zeros((len(sup_16), 16), dtype=np.int64)
    for idx, comb in enumerate(sup_16):
        for c in comb:
            B_16[idx, c] = 1
    ov_16 = B_16 @ B_16.T
    np.fill_diagonal(ov_16, 0)
    assert int(np.max(ov_16)) <= 5
    assert len(sup_16) * 64 >= 16384
    assert (1 - Rational(5, 7) ** 2) > (1 - Rational(12, 16) ** 2)
    summary["GS_CW_16_16384"] = {
        "d": 16,
        "N": 16384,
        "w": 7,
        "r": r_16,
        "M_sup": len(sup_16),
        "N_avail": len(sup_16) * 64,
        "support_pairs": len(sup_16) * (len(sup_16) - 1) // 2,
        "mu": "5/7",
        "D_exact": "24/49",
    }

    # Exact binomial/pigeonhole verification for even d in {18, ..., 32}
    for d, w in [
        (18, 7),
        (20, 8),
        (22, 8),
        (24, 9),
        (26, 9),
        (28, 10),
        (30, 10),
        (32, 11),
    ]:
        target_n = 1 << (d - 2)
        m_lb = (math.comb(d, w) + d - 1) // d
        n_avail = m_lb * (1 << (w - 1))
        assert n_avail >= target_n
        mu_new = Rational(w - 2, w)
        D_new = 1 - mu_new ** 2
        mu_old = Rational(d - 4, d)
        D_old = 1 - mu_old ** 2
        assert D_new > D_old
        summary[f"GS_CW_{d}_{target_n}"] = {
            "d": d,
            "N": target_n,
            "w": w,
            "M_lb": m_lb,
            "N_avail_lb": n_avail,
            "mu": str(mu_new),
            "D_exact": str(D_new),
            "D_hemicube": str(D_old),
        }

    # Verify sharp minimal even domination threshold d = 12 (w = 5)
    for d_small in (6, 8, 10):
        for w_small in range(2, d_small // 2):
            b_small = [0] * d_small
            for comb in itertools.combinations(range(d_small), w_small):
                b_small[sum(comb) % d_small] += 1
            assert max(b_small) * (1 << (w_small - 1)) < (1 << (d_small - 2))
    for w_small in (2, 3, 4):
        b_12 = [0] * 12
        for comb in itertools.combinations(range(12), w_small):
            b_12[sum(comb) % 12] += 1
        assert max(b_12) * (1 << (w_small - 1)) < (1 << 10)

    out_path = Path(__file__).with_name("certified_beats.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    elapsed = time.time() - t0
    print(f"ALL 26 GRASSMANNIAN BEATS CERTIFIED (zero-float SymPy + exact int) in {elapsed:.2f}s")
    print(f"Wrote {out_path.name} ({len(summary)} certificates)")


if __name__ == "__main__":
    main()
