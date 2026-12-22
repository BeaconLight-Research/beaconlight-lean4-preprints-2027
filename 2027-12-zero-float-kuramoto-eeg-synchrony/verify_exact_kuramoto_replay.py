#!/usr/bin/env python3
"""
Standalone Zero-Float Exact-Integer Verifier for Preprint #27:
Zero-Float Exact-Integer Kuramoto Phase-Synchrony & Order-Invariant Multi-Channel EEG Replay.

Pure Python 3 stdlib, zero third-party deps, -O-safe (0 bare asserts).
"""
import hashlib
import json
import math
import random
import struct
import sys

Q30 = 1 << 30


def fail(msg: str) -> None:
    raise SystemExit(f"VERIFY_FAIL: {msg}")


def f32(x: float) -> float:
    return struct.unpack("<f", struct.pack("<f", x))[0]


def project_unit_q30(x: int, y: int) -> tuple:
    """Exact integer isqrt unit-circle projection in Q30."""
    r2 = x * x + y * y
    if r2 == 0:
        return (Q30, 0)
    r = math.isqrt(r2)
    if r == 0:
        return (Q30, 0)
    u = (x * Q30) // r
    v = (y * Q30) // r
    return (u, v)


def kuramoto_r2_int(channels_uv: list) -> tuple:
    """Return exact integer numerator (sum_u^2 + sum_v^2) and denominator (N * sum(u^2 + v^2))."""
    n = len(channels_uv)
    su = sum(u for u, _ in channels_uv)
    sv = sum(v for _, v in channels_uv)
    sq_sum = sum(u * u + v * v for u, v in channels_uv)
    num = su * su + sv * sv
    den = n * sq_sum
    return num, den, su, sv


def kuramoto_r2_f32(channels_uv: list) -> float:
    """IEEE-754 float32 sequential channel summation (order-sensitive)."""
    inv_q30 = f32(1.0 / float(Q30))
    su = f32(0.0)
    sv = f32(0.0)
    for u, v in channels_uv:
        su = f32(su + f32(float(u) * inv_q30))
        sv = f32(sv + f32(float(v) * inv_q30))
    n = f32(float(len(channels_uv)))
    return f32(f32(f32(su * su) + f32(sv * sv)) / f32(n * n))


def main() -> int:
    rng = random.Random(20261221)
    n_channels = 23
    n_epochs = 1000

    int_drift_count = 0
    f32_drift_count = 0
    f32_max_drift = 0.0
    bound_violations = 0
    digest_acc = hashlib.sha256()

    for ep in range(n_epochs):
        # Generate realistic multi-scale 23-channel analytic signals (high-amplitude spike + low-amplitude channels)
        ch = []
        for c in range(n_channels):
            scale = 10_000_000 if c in (0, 1) else rng.randint(50, 50_000)
            x = rng.randint(-scale, scale)
            y = rng.randint(-scale, scale)
            ch.append(project_unit_q30(x, y))

        # 4 orderings: forward, reverse, interleaved, seeded shuffle
        ch_rev = list(reversed(ch))
        ch_inter = ch[0::2] + ch[1::2]
        ch_shuf = list(ch)
        rng.shuffle(ch_shuf)

        num0, den0, su0, sv0 = kuramoto_r2_int(ch)
        if not (0 <= num0 <= den0):
            bound_violations += 1
        digest_acc.update(f"{ep}:{num0}:{den0}\n".encode("ascii"))

        for alt in (ch_rev, ch_inter, ch_shuf):
            num_a, den_a, su_a, sv_a = kuramoto_r2_int(alt)
            if (num_a, den_a, su_a, sv_a) != (num0, den0, su0, sv0):
                int_drift_count += 1

        # Compare float32 order sensitivity on raw scaled channel sums (amplified realistic EEG microvolt range)
        f_base = kuramoto_r2_f32(ch)
        f_rev = kuramoto_r2_f32(ch_rev)
        f_shuf = kuramoto_r2_f32(ch_shuf)
        d_f32 = max(abs(f_base - f_rev), abs(f_base - f_shuf))
        if d_f32 > 0.0:
            f32_drift_count += 1
            if d_f32 > f32_max_drift:
                f32_max_drift = d_f32

    if int_drift_count != 0:
        fail(f"Integer replay drift detected: {int_drift_count}")
    if bound_violations != 0:
        fail(f"Cauchy-Schwarz bound violations: {bound_violations}")
    if f32_drift_count == 0:
        fail("Expected nonzero IEEE-754 float32 order drift across 1000 epochs")

    # Negative mutation control: corrupting a single channel MUST change the exact integer digest
    ch_sample = [project_unit_q30(1000 * (c + 1), -500 * (c + 2)) for c in range(n_channels)]
    ref_sig = kuramoto_r2_int(ch_sample)
    ch_corrupt = list(ch_sample)
    ch_corrupt[7] = (ch_corrupt[7][0] + 1, ch_corrupt[7][1])
    if kuramoto_r2_int(ch_corrupt) == ref_sig:
        fail("Negative control FAILED: 1-LSB channel corruption was not detected")

    out = {
        "status": "VERIFY_PASS",
        "channels": n_channels,
        "epochs": n_epochs,
        "integer_replay_drifts": int_drift_count,
        "cauchy_schwarz_violations": bound_violations,
        "float32_order_drift_epochs": f32_drift_count,
        "float32_max_abs_drift": f"{f32_max_drift:.3e}",
        "negative_control_1lsb_detected": True,
        "receipt_sha256": digest_acc.hexdigest(),
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
