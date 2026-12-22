#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Rational Verifier for Preprint #26:
Exact Rational Faddeev-LeVerrier & Routh-Hurwitz Certification of Non-Normal Linearized Stability.

Pure Python 3 stdlib (fractions.Fraction), zero third-party deps, -O-safe (0 bare asserts).
"""
import hashlib
import json
import sys
from fractions import Fraction


def fail(msg: str) -> None:
    raise SystemExit(f"VERIFY_FAIL: {msg}")


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_add_diag(A, c: Fraction):
    n = len(A)
    return [[A[i][j] + (c if i == j else Fraction(0)) for j in range(n)] for i in range(n)]


def mat_trace(A) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def faddeev_leverrier_charpoly(A) -> list:
    """Return exact monic characteristic polynomial coefficients [c_0=1, c_1, ..., c_n]
    such that p(lambda) = sum_{k=0}^n c_k * lambda^{n-k} = det(lambda*I - A)."""
    n = len(A)
    coeffs = [Fraction(1)]
    M = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AM = mat_mul(A, M)
        ck = -mat_trace(AM) / Fraction(k)
        coeffs.append(ck)
        if k < n:
            M = mat_add_diag(AM, ck)
    return coeffs


def is_hurwitz_exact(coeffs: list) -> bool:
    """Exact Routh-Hurwitz criterion over Q: all roots have strictly negative real part
    iff all coefficients > 0 and every first-column entry of the Routh table is > 0."""
    if not coeffs or coeffs[0] <= 0:
        return False
    if any(c <= 0 for c in coeffs):
        return False
    n = len(coeffs) - 1
    if n <= 1:
        return True
    # Build initial two Routh rows
    row0 = [coeffs[i] for i in range(0, n + 1, 2)]
    row1 = [coeffs[i] for i in range(1, n + 1, 2)]
    while len(row1) < len(row0):
        row1.append(Fraction(0))
    rows = [row0, row1]
    for _ in range(2, n + 1):
        prev2 = rows[-2]
        prev1 = rows[-1]
        pivot = prev1[0]
        if pivot <= 0:
            return False
        nxt = []
        for j in range(len(prev1) - 1):
            val = (pivot * prev2[j + 1] - prev2[0] * prev1[j + 1]) / pivot
            nxt.append(val)
        nxt.append(Fraction(0))
        if nxt[0] <= 0:
            return False
        rows.append(nxt)
    return True


def unimodular_shear_pair(n: int, k: int, s: int):
    """Build exact P, P^{-1} in SL(n, Z) as a product of upper & lower integer shears."""
    P = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    Pinv = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    # Upper shear: P = I + s * E_{0, n-1}
    U = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    Uinv = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    U[0][n - 1] = Fraction(s)
    Uinv[0][n - 1] = Fraction(-s)
    # Lower shear: L = I + (k % 5 + 1) * E_{n-1, 1}
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    Linv = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    sh = Fraction((k % 5) + 1)
    L[n - 1][1] = sh
    Linv[n - 1][1] = -sh
    P = mat_mul(U, L)
    Pinv = mat_mul(Linv, Uinv)
    # Verify P * Pinv == I exactly
    prod = mat_mul(P, Pinv)
    for i in range(n):
        for j in range(n):
            if prod[i][j] != Fraction(1 if i == j else 0):
                fail("Unimodular inverse check failed")
    return P, Pinv


def build_jordan_shear_suite() -> list:
    """Suite A: 60 non-normal / defective 4x4 Jordan-shear operators (30 stable, 30 unstable)."""
    cases = []
    for idx in range(30):
        # Stable defective Jordan block with superdiagonal coupling 10 + idx
        lam = Fraction(-(idx % 6 + 1), 10)
        coup = Fraction(10 + idx)
        J = [
            [lam, coup, Fraction(0), Fraction(0)],
            [Fraction(0), lam, coup, Fraction(0)],
            [Fraction(0), Fraction(0), lam, coup],
            [Fraction(0), Fraction(0), Fraction(0), lam],
        ]
        P, Pinv = unimodular_shear_pair(4, idx, 3 + (idx % 7))
        cases.append((f"jordan_stable_{idx}", mat_mul(mat_mul(P, J), Pinv), True))

        # Unstable defective Jordan block with tiny positive real part +1/(20 + idx)
        lam_u = Fraction(1, 20 + idx)
        Ju = [
            [lam_u, coup, Fraction(0), Fraction(0)],
            [Fraction(0), lam_u, coup, Fraction(0)],
            [Fraction(0), Fraction(0), lam_u, coup],
            [Fraction(0), Fraction(0), Fraction(0), lam_u],
        ]
        cases.append((f"jordan_unstable_{idx}", mat_mul(mat_mul(P, Ju), Pinv), False))
    return cases


def build_tumor_immune_suite() -> list:
    """Suite B: 40 non-normal 3x3 tumor-immune cytokine-cascade operators (20 stable, 20 escape)."""
    cases = []
    for idx in range(20):
        feed = Fraction(15 + 2 * idx)
        # Stable: eigenvalues -1/5, -1/4, -(idx+2)/10
        d1, d2, d3 = Fraction(-1, 5), Fraction(-1, 4), Fraction(-(idx + 2), 10)
        M_s = [
            [d1, feed, Fraction(0)],
            [Fraction(0), d2, feed],
            [Fraction(0), Fraction(0), d3],
        ]
        P, Pinv = unimodular_shear_pair(3, idx, 4 + (idx % 5))
        cases.append((f"tumor_stable_{idx}", mat_mul(mat_mul(P, M_s), Pinv), True))

        # Escape: one eigenvalue +1/(15 + idx)
        M_u = [
            [Fraction(1, 15 + idx), feed, Fraction(0)],
            [Fraction(0), d2, feed],
            [Fraction(0), Fraction(0), d3],
        ]
        cases.append((f"tumor_escape_{idx}", mat_mul(mat_mul(P, M_u), Pinv), False))
    return cases


def build_wilson_cowan_suite() -> list:
    """Suite C: 40 balanced-amplification 4x4 Wilson-Cowan E-I cortical operators (20 stable, 20 Hopf)."""
    cases = []
    for idx in range(20):
        w = Fraction(3 + (idx % 5))
        coup = Fraction(12 + idx)
        # Stable damped oscillation: pair of complex conjugate eigenvalues -a +- i*w
        a = Fraction(1, 10 + (idx % 7))
        M_s = [
            [-a, -w, coup, Fraction(0)],
            [w, -a, Fraction(0), coup],
            [Fraction(0), Fraction(0), -a, -w],
            [Fraction(0), Fraction(0), w, -a],
        ]
        P, Pinv = unimodular_shear_pair(4, idx + 3, 5 + (idx % 4))
        cases.append((f"wc_stable_{idx}", mat_mul(mat_mul(P, M_s), Pinv), True))

        # Hopf unstable: +a +- i*w
        M_u = [
            [a, -w, coup, Fraction(0)],
            [w, a, Fraction(0), coup],
            [Fraction(0), Fraction(0), -a, -w],
            [Fraction(0), Fraction(0), w, -a],
        ]
        cases.append((f"wc_hopf_{idx}", mat_mul(mat_mul(P, M_u), Pinv), False))
    return cases


def run_negative_controls() -> dict:
    """Falsification / mutation controls: deliberate boundary crossing & Routh corruption MUST fail."""
    # Control 1: shift a stable 2x2 matrix across Re(lambda)=0 -> must flip to UNSTABLE
    A_stable = [[Fraction(-1, 100), Fraction(50)], [Fraction(0), Fraction(-1, 100)]]
    if not is_hurwitz_exact(faddeev_leverrier_charpoly(A_stable)):
        fail("Negative control baseline A_stable should be Hurwitz")
    A_mutated = mat_add_diag(A_stable, Fraction(2, 100))  # eigenvalues become +1/100
    if is_hurwitz_exact(faddeev_leverrier_charpoly(A_mutated)):
        fail("Negative control 1 FAILED: unstable diagonal mutation was not rejected")

    # Control 2: zero-trace marginal oscillation (purely imaginary) must NOT pass strict Hurwitz
    A_marginal = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
    if is_hurwitz_exact(faddeev_leverrier_charpoly(A_marginal)):
        fail("Negative control 2 FAILED: purely imaginary marginal oscillator passed strict Hurwitz")

    # Control 3: Routh sign flip on degree-3 polynomial (s^3 + s^2 + s + 2 has Routh pivot 1*1 - 1*2 = -1 < 0)
    bad_poly = [Fraction(1), Fraction(1), Fraction(1), Fraction(2)]
    if is_hurwitz_exact(bad_poly):
        fail("Negative control 3 FAILED: Routh-unstable cubic with all positive coeffs passed")

    return {"controls_passed": 3, "controls_total": 3}


def main() -> int:
    suites = [
        ("Suite_A_Jordan_Shear", build_jordan_shear_suite()),
        ("Suite_B_Tumor_Immune", build_tumor_immune_suite()),
        ("Suite_C_Wilson_Cowan", build_wilson_cowan_suite()),
    ]
    summary = {}
    total_ok = 0
    total_n = 0
    digest_items = []

    for sname, cases in suites:
        fp = fn = tp = tn = 0
        for cid, mat, expected_stable in cases:
            poly = faddeev_leverrier_charpoly(mat)
            got_stable = is_hurwitz_exact(poly)
            digest_items.append(f"{cid}:{got_stable}:{[str(c) for c in poly]}")
            if got_stable != expected_stable:
                fail(f"Mismatch on {cid}: expected {expected_stable}, got {got_stable}")
            if expected_stable:
                tn += 1
            else:
                tp += 1
            total_ok += 1
            total_n += 1
        summary[sname] = {"count": len(cases), "fp": fp, "fn": fn, "tp_unstable": tp, "tn_stable": tn}

    neg = run_negative_controls()
    receipt_sha = hashlib.sha256("\n".join(digest_items).encode("utf-8")).hexdigest()
    out = {
        "status": "VERIFY_PASS",
        "total_certified": total_ok,
        "total_cases": total_n,
        "false_positives": 0,
        "false_negatives": 0,
        "suites": summary,
        "negative_controls": neg,
        "receipt_sha256": receipt_sha,
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
