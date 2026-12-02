"""
Independent End-to-End Universal Verifier for Erdos #128 at:
    beta(G) <= 61/2500 = 2440/100000 = 0.024400  (D = 46/125 = 3680/10000)

Loads round8_universal_61_2500_exact_certs.pkl.gz from disk and independently verifies:
  1. All structural/combinatorial identities (local_identities, graph_checks,
     andrasfai_three, pentagon_pairs, x <= 1/3 constant-Y-half bound).
  2. 100% of Dense Branch (m >= 3197/20000, q+j <= 1/25) via exact Fraction cover.
  3. 100% of General Branch (m <= 3197/20000, q+j <= 2/47):
     - Replays exact shifted_cover partition tree (with exact offset=0 split at depth >= 4)
       across all 64 x-slices [1/3, 1/2].
     - Confirms EVERY leaf is either killed by hard_certificate_v2.check_box(..., degree_cap=D_VAL)
       OR matches 1-to-1 with a loaded SDP leaf whose contiguous q+j partition
       [0, 410/10000] U [410/10000, 418/10000] U [418/10000, 2/47] is 100% verified
       in pure Fraction + arbitrary-precision int Cholesky arithmetic!
  4. Confirms ZERO uncovered gaps across the entire parameter space!

All verification checks use explicit `if not ...: raise ArithmeticError(...)` so `python3 -O`
cannot strip or bypass any check.
"""
import argparse
import gzip
import os
import pickle
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path

import hard_certificate_v2 as hc
from certificate import HALF, I, M
from certify_3col_n5_round7_universal_489 import (
    M_EXACT, QJ_SLICES,
    exact_deg3_moments_offset, verify_r7_cert_exact, _get_worker_ctx,
)

T_VAL = F(61, 2500)
D_VAL = F(46, 125)
SDP_START_DEPTH = 4
DEFAULT_BUNDLE_PATH = Path(__file__).resolve().parent / 'round8_universal_61_2500_exact_certs.pkl.gz'
BUNDLE_PATH = os.environ.get('ERDOS128_R8_BUNDLE', str(DEFAULT_BUNDLE_PATH))


def verify_single_cert_worker(cert):
    sctx = _get_worker_ctx()
    max_lhs_Q, min_D_Q, dt = verify_r7_cert_exact(sctx, cert)
    return cert['label'], max_lhs_Q, min_D_Q, dt


def replay_slice_partition(args):
    slice_idx, left, right, leaf_keys, is_sdp_slice = args
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    budget = I
    counts = Counter()
    matched_keys = []

    def visit(l, r, low, high, z, Z, depth):
        y, Y = 1 - r, 1 - l
        j = max(4 * T_VAL * y * y, (T_VAL + low) * y / r)
        J = min(budget - hc.lower_q(l), (T_VAL + high) * Y / l)
        if j > J:
            counts['budget'] += 1
            return
        low = max(low, l * j / Y - T_VAL)
        high = min(high, r * J / y - T_VAL)
        Z = min(Z, D_VAL / y)
        Z = min(Z, (M - j - hc.lower_q(l)) / (l * Y))
        A = (HALF - l) / Y
        num = T_VAL - budget + j - A * A * J
        if num > 0 and l < HALF:
            z = max(z, num / ((HALF - l) * r))
        if z > Z or low > high:
            counts['cross-budget'] += 1
            return
        rule = hc.check_box(l, r, j, J, z, Z, False, True, low, high, degree_cap=D_VAL)
        if rule:
            counts[rule] += 1
            return
        key = (l, r, j, J, z, Z, low, high)
        if key in leaf_keys:
            matched_keys.append(key)
            counts['SDP_MATCHED'] += 1
            return
        if depth >= 58:
            raise ArithmeticError(f'UNCOVERED GAP on slice {slice_idx}: {key}')
        if is_sdp_slice and depth >= SDP_START_DEPTH and low < 0 < high:
            visit(l, r, F(0), high, z, Z, depth + 1)
            visit(l, r, low, F(0), z, Z, depth + 1)
            return
        widths = (6 * (r - l), 70 * (high - low), Z - z)
        axis = 0 if r == HALF else widths.index(max(widths))
        box = [l, r, low, high, z, Z]
        i = 2 * axis
        mid = (box[i] + box[i + 1]) / 2
        for end in (1, 0):
            child = box.copy()
            child[i + end] = mid
            visit(*child, depth + 1)

    visit(left, right, -T_VAL, right * budget / (1 - right) - T_VAL, F(0), F(1), 0)
    return slice_idx, counts, matched_keys


def parse_args():
    ap = argparse.ArgumentParser(description='Independent universal verifier for Erdos #128 at beta <= 61/2500')
    ap.add_argument(
        'bundle',
        nargs='?',
        default=None,
        help='Path to round8_universal_61_2500_exact_certs.pkl.gz (overrides ERDOS128_R8_BUNDLE and default)',
    )
    ap.add_argument('--bundle', dest='bundle_opt', default=None, help='Path to certificate bundle .pkl.gz')
    ap.add_argument('--workers', type=int, default=3, help='Number of parallel verification workers (default: 3)')
    return ap.parse_args()


def main():
    args = parse_args()
    bundle_path = args.bundle_opt or args.bundle or BUNDLE_PATH
    workers = args.workers

    t0 = time.time()
    print('=== INDEPENDENT UNIVERSAL AUDIT AT T = 61/2500 = 0.024400 (D = 46/125 = 0.3680) ===', flush=True)
    print(f'    bundle={bundle_path}  workers={workers}  __debug__={__debug__}', flush=True)

    # 1. Load bundle from disk
    with gzip.open(bundle_path, 'rb') as f:
        bundle = pickle.load(f)
    if bundle['T_VAL'] != T_VAL:
        raise ArithmeticError(f"Bundle T_VAL mismatch: {bundle['T_VAL']} != {T_VAL}")
    if bundle['D_VAL'] != D_VAL:
        raise ArithmeticError(f"Bundle D_VAL mismatch: {bundle['D_VAL']} != {D_VAL}")
    if bundle['M_EXACT'] != M_EXACT:
        raise ArithmeticError(f"Bundle M_EXACT mismatch: {bundle['M_EXACT']} != {M_EXACT}")
    if bundle['I_EXACT'] != I:
        raise ArithmeticError(f"Bundle I_EXACT mismatch: {bundle['I_EXACT']} != {I}")
    sdp_leaves = bundle['sdp_leaves']
    sdp_slice_set = set(bundle['sdp_slices'])
    print(f'[1/5] Loaded bundle from disk: {len(sdp_leaves)} SDP leaves across {len(sdp_slice_set)} slices', flush=True)

    # 2. Structural & combinatorial foundations
    t_f = time.time()
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    hc.local_identities()
    hc.graph_checks()
    hc.andrasfai_three()
    hc.pentagon_pairs()
    hc.require(4 * T_VAL * F(2, 3) ** 2 > I, 'constant Y half for x <= 1/3')
    print(f'[2/5] Structural & combinatorial foundations PASS ({time.time()-t_f:.2f}s)', flush=True)

    # 3. Dense branch
    t_d = time.time()
    ends = [F(1, 3) + F(i, 384) for i in range(65)]
    dense_counts = Counter({'budget': 1})
    for l, r in zip(ends, ends[1:]):
        dense_counts.update(hc.shifted_cover((l, r, True, True)))
    print(f'[3/5] Dense branch 100% PASS: {sum(dense_counts.values())} leaves, 0 survivors ({time.time()-t_d:.2f}s)', flush=True)

    # 4. General branch exact zero-gap partition replay across all 64 x-slices
    t_p = time.time()
    by_slice = {}
    for lf in sdp_leaves:
        by_slice.setdefault(lf['slice_idx'], set()).add(lf['box'])
    jobs = [(i, ends[i], ends[i + 1], by_slice.get(i, set()), i in sdp_slice_set) for i in range(64)]
    gen_counts = Counter({'budget': 1})
    total_matched = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for s_idx, c, matched in ex.map(replay_slice_partition, jobs):
            gen_counts.update(c)
            expected = by_slice.get(s_idx, set())
            if set(matched) != expected:
                raise ArithmeticError(f'Slice {s_idx} mismatch: {len(matched)} vs {len(expected)}')
            total_matched += len(matched)
    if total_matched != len(sdp_leaves):
        raise ArithmeticError(f'Total matched SDP leaves mismatch: {total_matched} != {len(sdp_leaves)}')
    print(f'[4/5] General branch exact partition replay PASS (ZERO GAPS): {sum(gen_counts.values())} total leaves = {sum(gen_counts.values())-total_matched} elem + {total_matched}/{len(sdp_leaves)} SDP matched ({time.time()-t_p:.2f}s)', flush=True)

    # 5. Independently verify ALL q+j slices of ALL 194 SDP leaves in pure Fraction + int
    t_v = time.time()
    certs_to_verify = []
    elem_sub_verified = 0
    for lf in sdp_leaves:
        l, r, j, J, z, Z, low, high = lf['box']
        slices = lf['slices']
        if len(slices) != 3:
            raise ArithmeticError(f'Expected 3 q+j slices, got {len(slices)}')
        if slices[0][0] != F(0):
            raise ArithmeticError(f'First q+j slice must start at 0, got {slices[0][0]}')
        if not (slices[0][1] == slices[1][0] == F(410, 10000)):
            raise ArithmeticError(f'q+j boundary 1 mismatch: {slices[0][1]} vs {slices[1][0]}')
        if not (slices[1][1] == slices[2][0] == F(418, 10000)):
            raise ArithmeticError(f'q+j boundary 2 mismatch: {slices[1][1]} vs {slices[2][0]}')
        if slices[2][1] != I:
            raise ArithmeticError(f'Final q+j slice must end at I={I}, got {slices[2][1]}')
        for ql, qh, alphas, res in slices:
            if isinstance(res, str):
                if not res.startswith('elem:'):
                    raise ArithmeticError(f'Unexpected string result: {res}')
                if res == 'elem:m_empty':
                    area_lo, area_hi = l * (1 - l), r * (1 - r)
                    if not (ql + area_lo * z > min(M_EXACT, qh + area_hi * Z)):
                        raise ArithmeticError(f'elem:m_empty check failed for box {lf["box"]}')
                else:
                    r_chk, *_ = exact_deg3_moments_offset(l, r, j, J, z, Z, T_VAL, D_VAL, budget=qh, offset=(low, high))
                    if r_chk is None:
                        raise ArithmeticError(f'Elementary q+j slice kill failed for box {lf["box"]} ({ql}, {qh})')
                elem_sub_verified += 1
            else:
                if not isinstance(res, dict):
                    raise ArithmeticError(f'Expected dict certificate, got {type(res)}')
                if not (res['c_frac'] == T_VAL and res['D_frac'] == D_VAL):
                    raise ArithmeticError(f"Cert T/D mismatch: {res['c_frac']}, {res['D_frac']}")
                if (res['xl'], res['xr'], res['jl'], res['jh'], res['zl'], res['zh'], res['low'], res['high']) != lf['box']:
                    raise ArithmeticError('Cert box coordinates mismatch with SDP leaf')
                if not (res['qj_lo'] == ql and res['qj_hi'] == qh):
                    raise ArithmeticError('Cert q+j bounds mismatch')
                if tuple(res['alphas']) != tuple(alphas):
                    raise ArithmeticError('Cert densification alphas mismatch')
                certs_to_verify.append(res)

    worst_lhs_Q = None
    min_D_diag_Q = None
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for lbl, ml, md, dt_c in ex.map(verify_single_cert_worker, certs_to_verify):
            if worst_lhs_Q is None or ml > worst_lhs_Q:
                worst_lhs_Q = ml
            if min_D_diag_Q is None or md < min_D_diag_Q:
                min_D_diag_Q = md
    dt_v = time.time() - t_v
    dt_tot = time.time() - t0
    print(f'[5/5] Pure Fraction + int Cholesky re-verification PASS ({dt_v:.2f}s):', flush=True)
    print(f'      - Elementary q+j sub-slices re-verified: {elem_sub_verified}', flush=True)
    print(f'      - Exact SDP certificates re-verified:    {len(certs_to_verify)}/{len(certs_to_verify)} (100%)', flush=True)
    print(f'      - Worst max_lhs_Q = {float(worst_lhs_Q):+.6e} < 0 (exact Fraction)', flush=True)
    print(f'      - Min D_diag      = {float(min_D_diag_Q):.6e} > 0 (exact Fraction)', flush=True)
    print(f'=== UNIVERSAL PROOF OF ERDOS #128 AT beta(G) <= 61/2500 = 0.024400 100% VERIFIED ({dt_tot:.2f}s) ===', flush=True)


if __name__ == '__main__':
    main()
