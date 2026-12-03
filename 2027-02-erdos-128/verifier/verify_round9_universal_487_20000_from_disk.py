"""
Independent End-to-End Universal Verifier for Erdos #128 at:
    beta(G) <= 487/20000 = 2435/100000 = 0.024350  (D = 1473/4000 = 0.368250)

Hardened for python3 -O execution: explicit ArithmeticError checks throughout
the core verifier and certificate routines (never bypassed by -O). Explicitly
verifies the hard_certificate_v2.classify degree_cap default-binding fix and
passes degree_cap=D_VAL explicitly throughout.
"""
import argparse
import gzip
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

T_VAL = F(487, 20000)
D_VAL = F(1473, 4000)
SDP_START_DEPTH = 4
SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_BUNDLE_PATH = SCRIPT_DIR / 'round9_universal_487_20000_exact_certs.pkl.gz'


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def verify_single_cert_worker(cert):
    sctx = _get_worker_ctx()
    max_lhs_Q, min_D_Q, dt = verify_r7_cert_exact(sctx, cert)
    require(max_lhs_Q < 0, f'Cert {cert["label"]} failed: max_lhs_Q={max_lhs_Q} >= 0')
    require(min_D_Q > 0, f'Cert {cert["label"]} failed: min_D_Q={min_D_Q} <= 0')
    return cert['label'], max_lhs_Q, min_D_Q, dt


def replay_slice_partition(args):
    slice_idx, left, right, leaf_keys, is_sdp_slice = args
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')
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


def main():
    ap = argparse.ArgumentParser(description='Independent universal verifier for Erdos #128 at beta <= 487/20000')
    ap.add_argument('--bundle', type=Path, default=DEFAULT_BUNDLE_PATH, help='Path to certificate bundle .pkl.gz')
    ap.add_argument('--workers', type=int, default=3, help='Number of parallel worker processes')
    args = ap.parse_args()

    t0 = time.time()
    print(f'=== INDEPENDENT UNIVERSAL AUDIT AT T = {T_VAL} = {float(T_VAL):.6f} (D = {D_VAL} = {float(D_VAL):.6f}) ===', flush=True)

    # 0. Verify degree_cap bug fix
    require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')

    # 1. Load bundle from disk
    with gzip.open(args.bundle, 'rb') as f:
        bundle = pickle.load(f)
    require(bundle['T_VAL'] == T_VAL, f'T_VAL mismatch: {bundle["T_VAL"]} != {T_VAL}')
    require(bundle['D_VAL'] == D_VAL, f'D_VAL mismatch: {bundle["D_VAL"]} != {D_VAL}')
    require(bundle['M_EXACT'] == M_EXACT, 'M_EXACT mismatch')
    require(bundle['I_EXACT'] == I, 'I_EXACT mismatch')
    sdp_leaves = bundle['sdp_leaves']
    sdp_slice_set = set(bundle['sdp_slices'])
    print(f'[1/5] Loaded bundle: {len(sdp_leaves)} SDP leaves across {len(sdp_slice_set)} slices ({sorted(sdp_slice_set)})', flush=True)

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
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for s_idx, c, matched in ex.map(replay_slice_partition, jobs):
            gen_counts.update(c)
            expected = by_slice.get(s_idx, set())
            require(set(matched) == expected, f'Slice {s_idx} mismatch: {len(matched)} vs {len(expected)}')
            total_matched += len(matched)
    require(total_matched == len(sdp_leaves), f'Total matched {total_matched} != {len(sdp_leaves)}')
    print(f'[4/5] General branch exact partition replay PASS (ZERO GAPS): {sum(gen_counts.values())} total leaves = {sum(gen_counts.values())-total_matched} elem + {total_matched}/{len(sdp_leaves)} SDP matched ({time.time()-t_p:.2f}s)', flush=True)

    # 5. Independently verify ALL q+j slices of ALL SDP leaves in pure Fraction + int
    t_v = time.time()
    certs_to_verify = []
    elem_sub_verified = 0
    for lf in sdp_leaves:
        l, r, j, J, z, Z, low, high = lf['box']
        slices = lf['slices']
        require(len(slices) == 3, f'Expected 3 q+j sub-slices, got {len(slices)}')
        require(slices[0][0] == F(0), 'q+j partition must start at 0')
        require(slices[0][1] == slices[1][0] == F(410, 10000), 'q+j split 1 mismatch')
        require(slices[1][1] == slices[2][0] == F(418, 10000), 'q+j split 2 mismatch')
        require(slices[2][1] == I, 'q+j partition must end at I=2/47')
        for ql, qh, alphas, res in slices:
            if isinstance(res, str):
                require(res.startswith('elem:'), f'Unexpected string res: {res}')
                if res == 'elem:m_empty':
                    area_lo, area_hi = l * (1 - l), r * (1 - r)
                    require(ql + area_lo * z > min(M_EXACT, qh + area_hi * Z), 'elem:m_empty invalid')
                else:
                    r_chk, *_ = exact_deg3_moments_offset(l, r, j, J, z, Z, T_VAL, D_VAL, budget=qh, offset=(low, high))
                    require(r_chk is not None, f'elem sub-slice failed re-check: {res}')
                elem_sub_verified += 1
            else:
                require(isinstance(res, dict), f'Expected cert dict, got {type(res)}')
                require(res['c_frac'] == T_VAL and res['D_frac'] == D_VAL, 'Cert T/D mismatch')
                require((res['xl'], res['xr'], res['jl'], res['jh'], res['zl'], res['zh'], res['low'], res['high']) == lf['box'], 'Cert box mismatch')
                require(res['qj_lo'] == ql and res['qj_hi'] == qh, 'Cert q+j bounds mismatch')
                require(tuple(res['alphas']) == tuple(alphas), 'Cert alphas mismatch')
                certs_to_verify.append(res)

    _get_worker_ctx()  # Build/warm local N=5 flag-algebra cache once before parallel verification
    worst_lhs_Q = None
    min_D_diag_Q = None
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for lbl, ml, md, dt_c in ex.map(verify_single_cert_worker, certs_to_verify):
            if worst_lhs_Q is None or ml > worst_lhs_Q:
                worst_lhs_Q = ml
            if min_D_diag_Q is None or md < min_D_diag_Q:
                min_D_diag_Q = md
    require(worst_lhs_Q is not None and worst_lhs_Q < 0, f'Worst max_lhs_Q >= 0: {worst_lhs_Q}')
    require(min_D_diag_Q is not None and min_D_diag_Q > 0, f'Min D_diag <= 0: {min_D_diag_Q}')
    dt_v = time.time() - t_v
    dt_tot = time.time() - t0
    print(f'[5/5] Exact Fraction + int Cholesky re-verification PASS ({dt_v:.2f}s):', flush=True)
    print(f'      - Elementary q+j sub-slices re-verified: {elem_sub_verified}', flush=True)
    print(f'      - Exact SDP certificates re-verified:    {len(certs_to_verify)}/{len(certs_to_verify)} (100%)', flush=True)
    print(f'      - Worst max_lhs_Q = {float(worst_lhs_Q):+.6e} < 0 (exact Fraction)', flush=True)
    print(f'      - Min D_diag      = {float(min_D_diag_Q):.6e} > 0 (exact Fraction)', flush=True)
    print(f'=== UNIVERSAL PROOF OF ERDOS #128 AT beta(G) <= {T_VAL} = {float(T_VAL):.6f} 100% VERIFIED ({dt_tot:.2f}s) ===', flush=True)


if __name__ == '__main__':
    main()
