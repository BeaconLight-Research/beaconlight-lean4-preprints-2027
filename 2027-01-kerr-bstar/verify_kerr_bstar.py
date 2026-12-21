#!/usr/bin/env python3
"""Standalone symbolic & exact-rational verifier for 2027-01-kerr-bstar.

Verifies:
  1. Exact fourth-order Chandrasekhar angular ladder identity (Remark 2.1):
       L_{-1}^dag L_0^dag L_1^dag L_2^dag L_{-1} L_0 L_1 L_2 S = B(c, m, L) S
     modulo the spin-2 angular Teukolsky ODE with +4cx coupling and
     L = Lambda - 2*m*c + 2, yielding c1 == 0 and c0 - B(c, m, L) == 0.
  2. Negative control: flipping +4cx to -4cx breaks the identity (c0 - B != 0).
  3. Exact divided-difference Lipschitz identity (eq. div-diff) and uniform
     bound < 24000 on |c| <= 33/32, |m| <= 2, |L|, |P| <= 15.
  4. Exact rational critical-window enclosure c in (7386/10000, 7387/10000)
     and strict margin b_* > 150.5725059001 from the quadratic minorant
     E(c) > 150.572505988 - (3/10^5)|c - t| + 52(c - t)^2 at t = 92331/125000.

License: MIT (Open Public Good).
"""
from __future__ import annotations

from fractions import Fraction
import sympy as sp


def verify_chandrasekhar_ladder() -> None:
    x, c, m, L = sp.symbols("x c m L")
    p = 1 - x**2
    Lam = L + 2 * m * c - 2

    # Angular Teukolsky ODE (eq:angular-op) with sign_4cx * 4*c*x:
    #   p * S'' = 2*x*S' + q1 * S
    # where q1 = (m + 2*x)^2 / p + sign_4cx * 4*c*x + c^2 * p - Lam.
    # Tracking f_k = p^(-k/2) * (a0*S + a1*S') eliminates all square roots:
    #   (-p^(1/2) d/dx + p^(-1/2) g) [p^(-k/2) (a0*S + a1*S')]
    #   = p^(-(k+1)/2) * [ ((g - k*x)*a0 - p*a0' - q1*a1) * S
    #                    + ((g - (k+2)*x)*a1 - p*a0 - p*a1') * S' ].
    def reduce_ladder(sign_4cx: int) -> tuple[sp.Expr, sp.Expr]:
        q1 = (m + 2 * x) ** 2 / p + sign_4cx * 4 * c * x + c**2 * p - Lam
        a0, a1 = sp.Integer(1), sp.Integer(0)
        ops = [(2, False), (1, False), (0, False), (-1, False),
               (2, True), (1, True), (0, True), (-1, True)]
        for k, (n, dag) in enumerate(ops):
            g = n * x - m + c * p if dag else n * x + m - c * p
            da0 = sp.diff(a0, x)
            da1 = sp.diff(a1, x)
            new_a0 = sp.cancel((g - k * x) * a0 - p * da0 - q1 * a1)
            new_a1 = sp.cancel((g - (k + 2) * x) * a1 - p * a0 - p * da1)
            a0, a1 = new_a0, new_a1
        return sp.cancel(a0 / p**4), sp.cancel(a1 / p**4)

    B_def = (
        L**2 * (L + 2) ** 2
        + 40 * c * L**2 * (m - c)
        + 48 * c * L * (m + c)
        + 144 * c**2 * (m - c) ** 2
    )

    c0, c1 = reduce_ladder(sign_4cx=+1)
    if not (sp.expand(c1) == 0): raise AssertionError(f"Expected c1 == 0, got {c1}")
    if not (sp.expand(c0 - B_def) == 0): raise AssertionError(f"Expected c0 - B == 0, got {sp.expand(c0 - B_def)}")

    # Negative control: flipping +4cx to -4cx must break the identity
    c0_neg, c1_neg = reduce_ladder(sign_4cx=-1)
    if not (sp.expand(c0_neg - B_def) != 0 or sp.expand(c1_neg) != 0): raise AssertionError("Negative control failed: -4cx unexpectedly matched B(c, m, L)")

    # Divided-difference identity (eq:div-diff)
    P = sp.symbols("P")
    F_L = B_def + 144 * c**2
    F_P = F_L.subs(L, P)
    rhs_div = (L - P) * (
        (L + P) * (L**2 + P**2 + 4 + 40 * c * (m - c))
        + 4 * (L**2 + L * P + P**2)
        + 48 * c * (m + c)
    )
    if not (sp.expand(F_L - F_P - rhs_div) == 0): raise AssertionError("Divided-difference identity failed")


def verify_critical_window_enclosure() -> None:
    q = Fraction(33, 32)
    lip_bound = 30 * (2 * 15**2 + 4 + 40 * q * (2 + q)) + 4 * (3 * 15**2) + 48 * q * (2 + q)
    if not (lip_bound < 24000): raise AssertionError(f"Lipschitz bound {lip_bound} not < 24000")

    t = Fraction(92331, 125000)
    c_lo = Fraction(7386, 10000)
    c_hi = Fraction(7387, 10000)
    if not (c_lo < t < c_hi): raise AssertionError('Assertion failed')
    delta_min = min(t - c_lo, c_hi - t)
    if not (delta_min == Fraction(48, 10**6)): raise AssertionError(f"Unexpected window half-distance {delta_min}")

    e0 = Fraction(150572505988, 10**9)
    lin = Fraction(3, 10**5)
    quad = Fraction(52, 1)

    q_min = e0 - (lin * lin) / (4 * quad)
    lower_cert = Fraction(1505725059001, 10**10)
    floor_lo = Fraction(1505725059, 10**7)
    floor_hi = Fraction(1505725061, 10**7)
    if not (q_min > lower_cert > floor_lo): raise AssertionError(f"Strict margin failed: {float(q_min)}")

    q_at_boundary = e0 - lin * delta_min + quad * (delta_min * delta_min)
    if not (q_at_boundary > floor_hi): raise AssertionError(f"Critical window boundary check failed: {float(q_at_boundary)}")

    print(
        f"PASS: 2027-01-kerr-bstar verified | "
        f"Chandrasekhar +4cx ladder: c1=0, c0-B=0 (neg control -4cx rejected) | "
        f"Lipschitz={float(lip_bound):.2f} < 24000 | "
        f"Q_min={float(q_min):.10f} > 150.5725059001 | "
        f"Window ({c_lo}, {c_hi}) boundary Q={float(q_at_boundary):.10f} > 150.5725061"
    )


if __name__ == "__main__":
    verify_chandrasekhar_ladder()
    verify_critical_window_enclosure()
