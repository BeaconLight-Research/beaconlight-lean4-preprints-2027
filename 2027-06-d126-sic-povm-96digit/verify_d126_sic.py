#!/usr/bin/env python3
"""
Standalone high-precision verifier for the d = 126 Weyl-Heisenberg SIC-POVM
fiducial witness and extended Clifford inequivalence certificate (v2.1).

Independently verifies and prints every claim in Table 1 of main.tex:
  1. Unit normalization (exact mpmath mp.mpf comparison, no float underflow).
  2. All d^2 - 1 = 15,875 nontrivial Weyl-Heisenberg squared overlaps vs 1/127.
  3. Genuine extended Clifford group EC(126) odd-torsion invariants J_m(psi) in R
     for m in {3, 7, 9} (30-digit real parts and exact max |Im J_m(psi)|).
  4. Order-2 torsion sum I_2(psi) = sum_{(a,b) in H_2} sqrt(127) <psi|D_{a,b}|psi>
     (real and imaginary parts, confirming -3.0 vs +3.0).
  5. Invariance of J_m across ALL SIX extended Clifford generators:
       - X = D_{1,0}
       - Z = D_{0,1}
       - DFT F
       - Phase gate P = diag(tau^{j^2})
       - Multiplicative scaling permutation S_5 |j> = |5j mod 126>
       - Anti-unitary complex conjugation J |psi> = |conj(psi)>
     for both psi_fresh (115 dps) and psi_ref (85 dps).

Usage:
    python3 verify_d126_sic.py [d126_fiducial_witness_96digit.json]

Requires only Python 3 and `mpmath`.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import mpmath as mp


def dft_126(vec: list[mp.mpc], omega_pow: list[mp.mpc]) -> list[mp.mpc]:
    """Exact 126-point DFT via 9 x 14 Cooley-Tukey factorization."""
    d = 126
    n1, n2 = 9, 14
    stage1 = [[mp.mpc(0)] * n2 for _ in range(n1)]
    for j1 in range(n1):
        for k2 in range(n2):
            s = mp.mpc(0)
            step = (k2 * n1) % d
            idx = 0
            for j2 in range(n2):
                s += vec[j1 + n1 * j2] * omega_pow[idx]
                idx = (idx + step) % d
            stage1[j1][k2] = s
    out = [mp.mpc(0)] * d
    for k2 in range(n2):
        for k1 in range(n1):
            k = k2 + n2 * k1
            s = mp.mpc(0)
            for j1 in range(n1):
                s += stage1[j1][k2] * omega_pow[(j1 * k) % d]
            out[k] = s
    return out


def compute_invariants_only(
    psi: list[mp.mpc],
    d: int,
    omega_pow: list[mp.mpc],
    tau_pow: list[mp.mpc],
) -> dict[int, mp.mpc]:
    """Compute EC(d) invariants J_m(psi) = sum_{(a,b) in H_m} (sqrt(d+1) <psi|D_{a,b}|psi>)^m."""
    psi_conj = [mp.conj(z) for z in psi]
    s_d1 = mp.sqrt(d + 1)
    two_d = 2 * d
    out = {}
    for m in (3, 7, 9):
        step = d // m
        acc = mp.mpc(0)
        for u in range(m):
            a = u * step
            f_a = [psi_conj[j] * psi[(j - a) % d] for j in range(d)]
            for v in range(m):
                if u == 0 and v == 0:
                    continue
                b = v * step
                s = mp.mpc(0)
                for j in range(d):
                    s += f_a[j] * omega_pow[(b * j) % d]
                ov = tau_pow[(-a * b) % two_d] * s
                acc += (s_d1 * ov) ** m
        out[m] = acc
    return out


def apply_generators(
    psi: list[mp.mpc],
    d: int,
    omega_pow: list[mp.mpc],
    tau_pow: list[mp.mpc],
) -> dict[str, list[mp.mpc]]:
    """Apply all six extended Clifford EC(126) generators to psi."""
    two_d = 2 * d
    inv_sqrt_d = mp.mpf(1) / mp.sqrt(d)

    # X = D_{1,0}: X|j> = |j+1 mod d> => (X psi)_j = psi_{(j-1) mod d}
    psi_X = [psi[(j - 1) % d] for j in range(d)]

    # Z = D_{0,1}: Z|j> = omega^j |j>
    psi_Z = [omega_pow[j] * psi[j] for j in range(d)]

    # DFT F: (F psi)_k = (1/sqrt(d)) sum_j omega^{j k} psi_j
    psi_F = [z * inv_sqrt_d for z in dft_126(psi, omega_pow)]

    # Phase gate P = diag(tau^{j^2})
    psi_P = [tau_pow[(j * j) % two_d] * psi[j] for j in range(d)]

    # Multiplicative scaling permutation S_5 |j> = |5j mod 126>
    psi_S5 = [mp.mpc(0)] * d
    for j in range(d):
        psi_S5[(5 * j) % d] = psi[j]

    # Anti-unitary complex conjugation J |psi> = |conj(psi)>
    psi_J = [mp.conj(z) for z in psi]

    return {
        "X": psi_X,
        "Z": psi_Z,
        "F": psi_F,
        "P": psi_P,
        "S5": psi_S5,
        "J": psi_J,
    }


def verify_fiducial(amps: list[list[str]], dps: int) -> dict:
    mp.mp.dps = dps
    d = len(amps)
    if not (d == 126): raise AssertionError(f"Expected d=126, got {d}")
    two_d = 2 * d
    psi = [mp.mpc(mp.mpf(r), mp.mpf(i)) for r, i in amps]
    psi_conj = [mp.conj(z) for z in psi]

    # 1. Unit norm check
    norm2 = mp.fsum(mp.re(z) ** 2 + mp.im(z) ** 2 for z in psi)
    norm_err = abs(norm2 - 1)

    pi = mp.pi
    tau = -mp.exp(mp.mpc(0, pi / d))
    tau_pow = [tau ** k for k in range(two_d)]
    omega_pow = [mp.exp(mp.mpc(0, 2 * pi * k / d)) for k in range(d)]

    target = mp.mpf(1) / mp.mpf(d + 1)
    max_dev = mp.mpf(0)
    s_d1 = mp.sqrt(d + 1)
    J = {3: mp.mpc(0), 7: mp.mpc(0), 9: mp.mpc(0)}
    I2 = mp.mpc(0)
    half_d = d // 2

    # 2. All d^2 - 1 Weyl-Heisenberg overlaps via exact 126-point DFT per shift a
    for a in range(d):
        f_a = [psi_conj[j] * psi[(j - a) % d] for j in range(d)]
        dft_vals = dft_126(f_a, omega_pow)
        for b in range(d):
            if a == 0 and b == 0:
                continue
            ov_sq = mp.re(dft_vals[b]) ** 2 + mp.im(dft_vals[b]) ** 2
            dev = abs(ov_sq - target)
            if dev > max_dev:
                max_dev = dev
            if (a % half_d == 0) and (b % half_d == 0):
                ov = tau_pow[(-a * b) % two_d] * dft_vals[b]
                I2 += s_d1 * ov
            for m in (3, 7, 9):
                step = d // m
                if (a % step == 0) and (b % step == 0):
                    ov = tau_pow[(-a * b) % two_d] * dft_vals[b]
                    J[m] += (s_d1 * ov) ** m

    # 3. Invariance check across all six extended Clifford EC(126) generators
    gen_states = apply_generators(psi, d, omega_pow, tau_pow)
    gen_errs: dict[str, mp.mpf] = {}
    for name, g_psi in gen_states.items():
        J_g = compute_invariants_only(g_psi, d, omega_pow, tau_pow)
        gen_errs[name] = max(abs(J[m] - J_g[m]) for m in (3, 7, 9))

    max_gen_err = max(gen_errs.values())
    max_J_imag = max(abs(mp.im(J[m])) for m in (3, 7, 9))

    return {
        "dimension": d,
        "dps": dps,
        "norm_err": norm_err,
        "max_overlap_dev": max_dev,
        "J3": J[3],
        "J7": J[7],
        "J9": J[9],
        "max_J_imag": max_J_imag,
        "I2": I2,
        "generator_checks": gen_errs,
        "max_generator_err": max_gen_err,
    }


def main() -> int:
    path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parent / "d126_fiducial_witness_96digit.json"
    )
    data = json.loads(path.read_text(encoding="utf-8"))
    t0 = time.perf_counter()

    fresh = verify_fiducial(data["fiducial_fresh_115d"], dps=115)
    ref = verify_fiducial(data["fiducial_reference_75d"], dps=85)
    elapsed = round(time.perf_counter() - t0, 2)

    # Exact mp.mpf comparisons (no IEEE-754 underflow)
    mp.mp.dps = 115
    fresh_ok = (
        fresh["norm_err"] < mp.mpf("1e-110")
        and fresh["max_overlap_dev"] < mp.mpf("1e-95")
        and fresh["max_J_imag"] < mp.mpf("1e-110")
        and fresh["max_generator_err"] < mp.mpf("1e-110")
        and abs(mp.re(fresh["I2"]) - mp.mpf("-3")) < mp.mpf("1e-90")
        and abs(mp.im(fresh["I2"])) < mp.mpf("1e-110")
    )
    ref_ok = (
        ref["norm_err"] < mp.mpf("1e-70")
        and ref["max_overlap_dev"] < mp.mpf("1e-39")
        and ref["max_J_imag"] < mp.mpf("1e-80")
        and ref["max_generator_err"] < mp.mpf("1e-80")
        and abs(mp.re(ref["I2"]) - mp.mpf("3")) < mp.mpf("1e-35")
        and abs(mp.im(ref["I2"])) < mp.mpf("1e-80")
    )
    sep_J3 = abs(mp.re(fresh["J3"]) - mp.re(ref["J3"]))
    sep_J7 = abs(mp.re(fresh["J7"]) - mp.re(ref["J7"]))
    sep_J9 = abs(mp.re(fresh["J9"]) - mp.re(ref["J9"]))
    sep_I2 = abs(mp.re(fresh["I2"]) - mp.re(ref["I2"]))
    inequiv = (
        (sep_J3 > mp.mpf("0.5"))
        and (sep_J7 > mp.mpf("17.0"))
        and (sep_J9 > mp.mpf("22.0"))
        and (sep_I2 > mp.mpf("5.9"))
    )

    def fmt(r: dict) -> dict:
        return {
            "dimension": r["dimension"],
            "dps": r["dps"],
            "norm_err": mp.nstr(r["norm_err"], 6),
            "max_overlap_dev": mp.nstr(r["max_overlap_dev"], 6),
            "J3_real_30d": mp.nstr(mp.re(r["J3"]), 30),
            "J7_real_30d": mp.nstr(mp.re(r["J7"]), 30),
            "J9_real_30d": mp.nstr(mp.re(r["J9"]), 30),
            "max_J_imag": mp.nstr(r["max_J_imag"], 6),
            "I2_real": mp.nstr(mp.re(r["I2"]), 30),
            "I2_imag": mp.nstr(abs(mp.im(r["I2"])), 6),
            "generator_checks_max_Jm_diff": {
                k: mp.nstr(v, 6) for k, v in r["generator_checks"].items()
            },
            "max_generator_err": mp.nstr(r["max_generator_err"], 6),
        }

    report = {
        "elapsed_sec": elapsed,
        "fresh_fiducial": fmt(fresh),
        "reference_fiducial": fmt(ref),
        "invariant_separations": {
            "abs_diff_J3": mp.nstr(sep_J3, 10),
            "abs_diff_J7": mp.nstr(sep_J7, 10),
            "abs_diff_J9": mp.nstr(sep_J9, 10),
            "abs_diff_I2": mp.nstr(sep_I2, 10),
        },
        "clifford_inequivalence_proved": bool(inequiv),
        "verdict": "PASS" if (fresh_ok and ref_ok and inequiv) else "FAIL",
    }
    print(json.dumps(report, indent=2))
    return 0 if report["verdict"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
