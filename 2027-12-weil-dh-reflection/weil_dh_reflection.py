#!/usr/bin/env python3
"""Standalone exact-rational verifier for the Weil--DH rational reflection trap.

Usage:
    python3 weil_dh_reflection.py --self-test

Independently verifies the pinned 10^-24 outward-rounded contour moment boxes in
`weil_dh_nodal_compare.json` against `WeilDhReflection.lean` using Python stdlib
exact rational (`fractions.Fraction`) and integer arithmetic only:
  1. Both contour parameterizations ("9/4,1/60" and "19/8,1/72") agree bit-for-bit
     on all 6 moment intervals, each of exact width 10^-24, matching the 6 integer
     constants (za, zb, zc, da, db, dc) in `WeilDhReflection.lean`.
  2. Global positivity of W_zeta(r) via zb + 1 < 0 and zb^2 < za * zc.
  3. Exact scaled quadratic form identity D(p,q,e) - D(-p,q,e) = 2*(2*db + 1)*p*q.
  4. Mixed-moment symmetry control (setting d_b = 0 destroys sign separation).
  5. Farey neighbor minimality: q >= 1585 in (29/94, 460/1491), unique p = 489.
  6. Sign separation at +/- 489/1585 and strict-inclusion counterexamples
     663/2149 (both negative) and 1869/6058 (both positive) inside (29/94, 460/1491).
"""

import argparse
from decimal import Decimal
from fractions import Fraction as Q
import json
from pathlib import Path

SCALE = 10**24
P_MIN, Q_MIN = 489, 1585
L_FAREY = Q(29, 94)
U_FAREY = Q(460, 1491)


def require(ok: bool, detail: str) -> None:
    if not ok:
        raise ArithmeticError(detail)


def form(a: int, b: int, c: int, p: int, q: int, e: int) -> int:
    """Exact mirror of `WeilDhReflection.form` in Lean 4."""
    b_shift = (1 - e) if p < 0 else e
    return (a + e) * p * p + 2 * (b + b_shift) * p * q + (c + e) * q * q


def bounds(triple: tuple[int, int, int], p: int, q: int) -> tuple[int, int]:
    """Return (lower, upper) scaled integer bounds at r = p/q (q > 0)."""
    a, b, c = triple
    return (form(a, b, c, p, q, 0), form(a, b, c, p, q, 1))


def evaluate_corners(box: list[tuple[Q, Q]], r: Q) -> tuple[Q, Q]:
    """Evaluate a*r^2 + 2*b*r + c over all 8 corners of the rational interval box."""
    vals = [
        a * r * r + 2 * b * r + c
        for a in box[0]
        for b in box[1]
        for c in box[2]
    ]
    return (min(vals), max(vals))


def format_interval(iv: tuple[Q, Q], digits: int = 12) -> str:
    lo, hi = iv
    return f"[{float(lo):.{digits}e}, {float(hi):.{digits}e}]"


def load_pinned_moments(json_path: Path) -> tuple[str, list[tuple[Q, Q]], list[tuple[Q, Q]]]:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    center = data["center"]
    c1 = data["9/4,1/60"]
    c2 = data["19/8,1/72"]
    require(c1 == c2, "Contour parameterizations (9/4,1/60) and (19/8,1/72) disagree")

    def parse_lane(idx: int) -> list[tuple[Q, Q]]:
        box = []
        for coeff_idx in range(3):
            lo_s, hi_s = c1[coeff_idx][idx]
            lo, hi = Q(Decimal(lo_s)), Q(Decimal(hi_s))
            require(hi - lo == Q(1, SCALE), f"Interval width != 10^-24 at lane={idx}, coeff={coeff_idx}")
            box.append((lo, hi))
        return box

    return center, parse_lane(0), parse_lane(1)


def integer_box(box: list[tuple[Q, Q]]) -> tuple[int, int, int]:
    out = []
    for lo, hi in box:
        k_lo = lo * SCALE
        k_hi = hi * SCALE
        require(k_lo.denominator == 1 and k_hi.denominator == 1, "Non-integer scaled endpoint")
        require(k_hi.numerator == k_lo.numerator + 1, "Endpoint step != 1")
        out.append(k_lo.numerator)
    return (out[0], out[1], out[2])


def run_self_test() -> str:
    here = Path(__file__).resolve().parent
    json_path = here / "weil_dh_nodal_compare.json"
    lean_path = here / "WeilDhReflection.lean"

    center, z_box, d_box = load_pinned_moments(json_path)
    z_int = integer_box(z_box)
    d_int = integer_box(d_box)

    # 1. Verify all 6 integer endpoints match WeilDhReflection.lean verbatim
    lean_lines = lean_path.read_text(encoding="utf-8").splitlines()
    for lane, triple in (("z", z_int), ("d", d_int)):
        for letter, k in zip("abc", triple):
            expected_def = f"def {lane}{letter} : Int := {k}"
            require(expected_def in lean_lines, f"Lean mismatch: missing `{expected_def}`")
        require(bounds(triple, 0, 0) == (0, 0), "Zero check failed")

    za, zb, zc = z_int
    da, db, dc = d_int

    # 2. Global zeta positivity discriminant & DH indefinite shape
    require(za > 0 and zb + 1 < 0 and zb * zb < za * zc, "Zeta positive-definiteness failed")
    require(da > 0 and db > 0 and dc + 1 < 0, "DH indefinite shape failed")

    # 3. Reflection-difference identity: D(p,q,e) - D(-p,q,e) == 2*(2*db + 1)*p*q
    test_pairs = [
        (1, 1),
        (29, 94),
        (460, 1491),
        (P_MIN, Q_MIN),
        (663, 2149),
        (1869, 6058),
    ]
    for p, q in test_pairs:
        for e in (0, 1):
            lhs = form(da, db, dc, p, q, e) - form(da, db, dc, -p, q, e)
            rhs = 2 * (2 * db + 1) * p * q
            require(lhs == rhs, f"Difference identity failed at (p,q,e)=({p},{q},{e})")

    # 4. Farey neighbor identity and exhaustive q < 1585 exclusion
    R_MIN = Q(P_MIN, Q_MIN)
    require(U_FAREY - L_FAREY == Q(1, 94 * 1491), "Not Farey neighbors")
    require(L_FAREY < R_MIN < U_FAREY, "Mediant outside Farey interval")
    require(
        all((29 * q // 94 + 1) * 1491 >= 460 * q for q in range(1, Q_MIN)),
        "Found smaller denominator inside (29/94, 460/1491)",
    )
    require(
        (29 * Q_MIN // 94 + 1, (460 * Q_MIN - 1) // 1491) == (P_MIN, P_MIN),
        "Numerator at q=1585 not unique",
    )

    # 5. Exact corner vs scaled integer form check & sign separation at key rationals
    C_NEG = Q(663, 2149)
    C_POS = Q(1869, 6058)
    require(L_FAREY < C_NEG < R_MIN < C_POS < U_FAREY, "Counterexample ordering failed")

    eval_points = (
        Q(0), Q(1),
        L_FAREY, -L_FAREY,
        U_FAREY, -U_FAREY,
        R_MIN, -R_MIN,
        C_NEG, -C_NEG,
        C_POS, -C_POS,
    )
    results: dict[Q, tuple[tuple[Q, Q], tuple[Q, Q]]] = {}
    for r in eval_points:
        p, q = r.numerator, r.denominator
        z_direct = evaluate_corners(z_box, r)
        d_direct = evaluate_corners(d_box, r)
        z_scaled = tuple(Q(v, SCALE * q * q) for v in bounds(z_int, p, q))
        d_scaled = tuple(Q(v, SCALE * q * q) for v in bounds(d_int, p, q))
        require(z_scaled == z_direct, f"Zeta scaled/corner mismatch at r={r}")
        require(d_scaled == d_direct, f"DH scaled/corner mismatch at r={r}")
        require(z_direct[0] > 0, f"Zeta not strictly positive at r={r}")
        results[r] = (z_direct, d_direct)

    # Expected DH signs:
    # Negative at 0, +/-L_FAREY, -R_MIN, +/-C_NEG
    for r in (Q(0), L_FAREY, -L_FAREY, -R_MIN, C_NEG, -C_NEG):
        require(results[r][1][1] < 0, f"Expected W_DH({r}) < 0")
    # Positive at 1, +/-U_FAREY, +R_MIN, +/-C_POS
    for r in (Q(1), U_FAREY, -U_FAREY, R_MIN, C_POS, -C_POS):
        require(results[r][1][0] > 0, f"Expected W_DH({r}) > 0")

    # 6. Mixed-moment symmetry control (d_b = 0)
    no_mixed = [d_box[0], (Q(0), Q(0)), d_box[2]]
    nm_pos = evaluate_corners(no_mixed, R_MIN)
    nm_neg = evaluate_corners(no_mixed, -R_MIN)
    require(nm_pos == nm_neg and nm_neg[0] > 0, "Mixed-moment d_b=0 symmetry control failed")

    lines = [
        f"Center T = {center}; contours (9/4, 1/60) and (19/8, 1/72) agree to 10^-24.",
        "All 6 integer box endpoints match WeilDhReflection.lean.",
        "Zeta global positivity verified: za > 0, zb + 1 < 0, zb^2 < za*zc.",
        "Reflection identity verified: D(p,q,e) - D(-p,q,e) = 2*(2*db + 1)*p*q.",
        f"Farey minimality verified: q >= {Q_MIN} on (29/94, 460/1491), unique p = {P_MIN}.",
        f"Sign separation at +/-489/1585: W_DH(-489/1585) in {format_interval(results[-R_MIN][1])}, "
        f"W_DH(+489/1585) in {format_interval(results[R_MIN][1])}.",
        f"Strict-inclusion counterexamples in (29/94, 460/1491): "
        f"W_DH(+663/2149) in {format_interval(results[C_NEG][1])} (<0, no flip); "
        f"W_DH(-1869/6058) in {format_interval(results[-C_POS][1])} (>0, no flip).",
        f"Mixed-moment control (d_b = 0): W_DH(+/-489/1585) in {format_interval(nm_pos)} (both > 0).",
    ]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run full standalone exact-rational verification against pinned JSON and Lean.",
    )
    args = parser.parse_args()
    if not args.self_test:
        parser.error("specify --self-test")
    print(run_self_test())
    print("SELF_TEST_OK")


if __name__ == "__main__":
    main()
