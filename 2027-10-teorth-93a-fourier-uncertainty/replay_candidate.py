#!/usr/bin/env python3
"""Self-contained -O-safe verifier for control-2e-08.json (Teorth 93a / C_93).

Checks all bundled exact-rational and structural invariants of control-2e-08.json
with zero external dependencies and zero bare `assert` statements:
  1. Exact SHA-256 digest of control-2e-08.json.
  2. Exact scalar rational fields (base_witness, base_witness_sha256,
     base_cutoff_tc, new_cutoff_t1, claimed_U, zone_split, zone_end_T0).
  3. 64-mode dyadic vector invariants: length 64, all nonzero (13 positive,
     51 negative), every reduced denominator a pure power of 2 in [2^54, 2^60],
     and exact L_inf mode g_2 = -2584394672340715 / 2^60.
  4. Exact rational cutoff enclosure t1/(2*pi) < U < tc/(2*pi) using certified
     rational brackets on pi (35-digit exact decimal bounds).
  5. Mandatory --mutate negative control (exits 1 even under `python3 -B -O`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Fr
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
DEFAULT_CERT = HERE / "control-2e-08.json"
EXPECTED_SHA256 = "e671c6cd2502f50d8ae0a591f6b6f00066219dc23067cf4f16118ddf26c96aca"

# Certified 35-digit rational bracket: PI_LO < pi < PI_HI
PI_LO = Fr(31415926535897932384626433832795028, 10**34)
PI_HI = Fr(31415926535897932384626433832795029, 10**34)


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        raise SystemExit(1)


def is_power_of_two(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", nargs="?", type=Path, default=DEFAULT_CERT)
    parser.add_argument("--mutate", action="store_true", help="Negative control: perturb claimed_U (expect exit 1)")
    args = parser.parse_args()

    raw = args.candidate.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    print("Certificate SHA256:", digest, flush=True)
    if args.candidate.resolve() == DEFAULT_CERT.resolve():
        require(digest == EXPECTED_SHA256, f"SHA-256 mismatch: {digest} != {EXPECTED_SHA256}")

    cert = json.loads(raw.decode("utf-8"))
    if args.mutate:
        cert["claimed_U"] = "1/4"
        print("[MUTATE] Perturbed claimed_U -> 1/4 (expect exit 1)", flush=True)

    require(cert.get("base_witness") == "BCK-degree-16384.json", "Unexpected base_witness")
    require(
        cert.get("base_witness_sha256") == "ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8",
        "Unexpected base_witness_sha256",
    )

    tc = Fr(cert["base_cutoff_tc"])
    t1 = Fr(cert["new_cutoff_t1"])
    U = Fr(cert["claimed_U"])
    z_split = Fr(cert["zone_split"])
    z_end = int(cert["zone_end_T0"])

    require(tc == Fr(1906884279970892581, 10**18), f"Unexpected tc: {tc}")
    require(t1 == Fr(4767174289474163, 25 * 10**14), f"Unexpected t1: {t1}")
    require(U == Fr(2370997977345021857, 78125 * 10**14), f"Unexpected U: {U}")
    require(z_split == Fr(73, 10) and z_end == 440, f"Unexpected zone split/end: {z_split}, {z_end}")

    modes = [Fr(v) for v in cert["g_modes"]]
    require(len(modes) == 64, f"Expected 64 g_modes, got {len(modes)}")
    pos_cnt = sum(1 for g in modes if g > 0)
    neg_cnt = sum(1 for g in modes if g < 0)
    require(pos_cnt == 13 and neg_cnt == 51, f"Expected 13 pos / 51 neg modes, got {pos_cnt}/{neg_cnt}")
    for idx, g in enumerate(modes):
        q = g.denominator
        require(is_power_of_two(q) and 2**54 <= q <= 2**60, f"Mode {idx} denominator {q} not dyadic in [2^54, 2^60]")
    max_mode = max(modes, key=abs)
    require(max_mode == Fr(-2584394672340715, 2**60), f"Unexpected max-norm mode: {max_mode}")

    # Rigorous rational enclosure: t1 / (2*pi) < U < tc / (2*pi)
    # Since PI_LO < pi < PI_HI: t1/(2*PI_LO) > t1/(2*pi) and tc/(2*PI_HI) < tc/(2*pi)
    require(t1 / (2 * PI_LO) < U, "Failed lower enclosure t1/(2*pi) < U")
    require(U < tc / (2 * PI_HI), "Failed upper enclosure U < tc/(2*pi)")

    print(
        f"PASS: control-2e-08.json verified (-O safe) | 64 dyadic modes (13+, 51-, den in [2^54, 2^60]) | "
        f"t1/(2*pi) < U={float(U):.18f} < tc/(2*pi)",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
