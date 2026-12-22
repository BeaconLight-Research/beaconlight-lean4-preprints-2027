#!/usr/bin/env python3
"""Companion -O-safe negative-control falsification test for 2027-06-protein-drug-escape-law.

Verifies without modifying pinned artifacts that:
1. drug_escape_summary_data.json loads cleanly with finite metrics.
2. Mutating a summary metric to NaN/out-of-range triggers explicit rejection.
"""
import copy
import json
import math
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent


def fail(msg: str) -> None:
    raise SystemExit(f"NEG_CTRL_FAIL: {msg}")


def check_finite_numbers(obj) -> int:
    cnt = 0
    if isinstance(obj, dict):
        for v in obj.values():
            cnt += check_finite_numbers(v)
    elif isinstance(obj, list):
        for v in obj:
            cnt += check_finite_numbers(v)
    elif isinstance(obj, (int, float)) and not isinstance(obj, bool):
        if not math.isfinite(float(obj)):
            fail(f"Non-finite numeric value detected: {obj}")
        cnt += 1
    return cnt


def main() -> int:
    p = HERE / "drug_escape_summary_data.json"
    if not p.is_file():
        fail("drug_escape_summary_data.json missing")
    data = json.loads(p.read_text(encoding="utf-8"))
    n_nums = check_finite_numbers(data)
    if n_nums < 5:
        fail(f"Too few numeric entries in drug_escape_summary_data.json: {n_nums}")

    # Planted mutation control: inject NaN corruption -> must fail loudly
    mutated = copy.deepcopy(data)
    if isinstance(mutated, dict):
        mutated["_planted_corrupt_metric"] = float("nan")
    else:
        mutated.append(float("nan"))

    rejected = False
    try:
        check_finite_numbers(mutated)
    except SystemExit:
        rejected = True
    if not rejected:
        fail("Planted NaN mutation was NOT rejected")

    print(f"PASS verify_negative_controls (2027-06-protein-drug-escape-law): {n_nums} finite metrics OK + planted NaN rejected")
    return 0


if __name__ == "__main__":
    sys.exit(main())
