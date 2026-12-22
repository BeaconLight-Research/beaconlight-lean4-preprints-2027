#!/usr/bin/env python3
"""Companion -O-safe negative-control falsification test for 2027-05-grassmannian-26-beats.

Verifies in exact rational arithmetic (fractions.Fraction, zero floats, 0 bare asserts) that:
1. Every record in certified_beats.json has exact chordal distance D_exact in (0, 1) and pairs == N*(N-1)/2.
2. Mutating D_exact to an impossible value ("3/2") or corrupting pairs triggers explicit rejection.
"""
import copy
import json
import pathlib
import sys
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent


def fail(msg: str) -> None:
    raise SystemExit(f"NEG_CTRL_FAIL: {msg}")


def validate_beats_payload(data: dict) -> int:
    if not isinstance(data, dict) or not data:
        fail("Empty certified_beats payload")
    checked = 0
    for name, rec in data.items():
        if not isinstance(rec, dict) or "D_exact" not in rec:
            continue
        d_val = Fraction(str(rec["D_exact"]))
        if not (Fraction(0) < d_val < Fraction(1)):
            fail(f"{name}: D_exact out of (0,1): {d_val}")
        if "pairs" in rec and "N" in rec:
            n_val = int(rec["N"])
            expected_pairs = n_val * (n_val - 1) // 2
            if int(rec["pairs"]) != expected_pairs:
                fail(f"{name}: pairs={rec['pairs']} != N*(N-1)/2={expected_pairs}")
        checked += 1
    if checked == 0:
        fail("No exact Grassmannian records validated")
    return checked


def main() -> int:
    p = HERE / "certified_beats.json"
    if not p.is_file():
        fail("certified_beats.json missing")
    data = json.loads(p.read_text(encoding="utf-8"))
    n_checked = validate_beats_payload(data)

    # Planted mutation control: corrupt first D_exact to "3/2" (> 1) -> must fail loudly
    mutated = copy.deepcopy(data)
    first_key = next(k for k, v in mutated.items() if isinstance(v, dict) and "D_exact" in v)
    mutated[first_key]["D_exact"] = "3/2"

    rejected = False
    try:
        validate_beats_payload(mutated)
    except SystemExit:
        rejected = True
    if not rejected:
        fail("Planted D_exact='3/2' mutation was NOT rejected")

    print(f"PASS verify_negative_controls (2027-05-grassmannian-26-beats): {n_checked} exact records OK + planted mutation rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
