#!/usr/bin/env python3
"""
Independent End-to-End Exact Rational Verifier for Erdos Problem #128 Round 11:
    beta(G) <= 241/10000 = 482/20000 = 0.024100  (D = 3701/10000 = 0.370100)

Hardened for `python3 -O`: every check uses explicit `if not cond: raise ArithmeticError(...)`
so `-O` cannot strip or bypass any invariant.

Verifies:
  1. Exact parameter inequalities: P(D) < T, 4*T*(2/3)^2 > I, 2*M > 8*T.
  2. Combinatorial & algebraic foundations: local_identities, graph_checks, A3, C5 pairs.
  3. Dense branch (m >= M = 3197/20000, q+j <= 1/25): exact 64-slice cover + boundary_482.json.
  4. General branch (m <= M, q+j <= 2/47, x in [1/3, 1/2]):
     - Exact zero-gap branch-and-bound tree replay across ALL 64 slices (33 elementary + 31 SDP).
     - Exact contiguous q+j partition [0, 410/10000] U [410/10000, 418/10000] U [418/10000, 2/47]
       on every surviving SDP leaf, re-verifying every elementary sub-slice contradiction.
     - Full Farkas / flag-algebra contraction + integer Cholesky verification (`verify_r11_cert_exact`)
       across ALL exact SDP certificates, rebuilding the exact int64/120 Eriksson basis from scratch.
"""
import os
os.environ['RAYON_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['MKL_NUM_THREADS'] = '1'
os.environ['NUMEXPR_NUM_THREADS'] = '1'

import argparse
import gzip
import hashlib
import json
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from datetime import datetime, timezone
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import hard_certificate_v2 as hc
from certificate import HALF, I, M
from certify_3col_n5_round7_universal_489 import QJ_SLICES, M_EXACT, exact_deg3_moments_offset
from eriksson_exact import DK_GRID_Q, LAMS_Q, eriksson_row_specs_and_matrix
from run_full_64_482 import deserialize_cert, frac_to_str, str_to_frac
from test_hard_slices import ACTIVE_FAMS, get_worker_ctx_and_eb, verify_r11_cert_exact

T_VAL = F(241, 10000)
D_VAL = F(3701, 10000)
START_DEPTH = 4
ENDS = [F(1, 3) + F(i, 384) for i in range(65)]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ArithmeticError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def replay_sdp_slice_tree(slice_idx: int, left: F, right: F, leaf_boxes: set):
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')
    budget = I
    counts = Counter()
    matched = []
    max_depth_seen = 0

    def visit(l, r, low, high, z, Z, depth):
        nonlocal max_depth_seen
        if depth > max_depth_seen:
            max_depth_seen = depth
        y, Y = 1 - r, 1 - l
        j = max(4 * T_VAL * y * y, (T_VAL + low) * y / r)
        J = min(budget - hc.lower_q(l), (T_VAL + high) * Y / l)
        if j > J:
            counts['budget'] += 1
            return
        low = max(low, l * j / Y - T_VAL)
        high = min(high, r * J / y - T_VAL)
        Z = min(Z, D_VAL / y, (M - j - hc.lower_q(l)) / (l * Y))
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
        if depth >= START_DEPTH and key in leaf_boxes:
            matched.append(key)
            counts['SDP_MATCHED'] += 1
            return
        if depth >= 58:
            raise ArithmeticError(f'UNCOVERED GAP on slice {slice_idx} at depth {depth}: {key}')
        if depth >= START_DEPTH and low < 0 < high:
            visit(l, r, F(0), high, z, Z, depth + 1)
            visit(l, r, low, F(0), z, Z, depth + 1)
            return
        widths = (6 * (r - l), 70 * (high - low), Z - z)
        axis = 0 if r == HALF else widths.index(max(widths))
        box = [l, r, low, high, z, Z]
        idx = 2 * axis
        mid = (box[idx] + box[idx + 1]) / 2
        for end in (1, 0):
            child = box.copy()
            child[idx + end] = mid
            visit(*child, depth + 1)

    visit(left, right, -T_VAL, right * budget / (1 - right) - T_VAL, F(0), F(1), 0)
    return counts, matched, max_depth_seen


def verify_one_slice(args):
    slice_idx, path_str = args
    path = Path(path_str)
    t0 = time.time()
    digest = sha256_file(path)
    size = path.stat().st_size
    with gzip.open(path, 'rb') as f:
        data = json.loads(f.read().decode('utf-8'))

    require(data.get('certified') is True, f'Slice {slice_idx}: certified != True')
    require(data.get('verified_zero_float') is True, f'Slice {slice_idx}: verified_zero_float != True')
    require(int(data['slice_idx']) == slice_idx, f'Slice {slice_idx}: index mismatch')
    require(str_to_frac(data['T']) == T_VAL, f'Slice {slice_idx}: T mismatch')
    require(str_to_frac(data['D']) == D_VAL, f'Slice {slice_idx}: D mismatch')
    left, right = ENDS[slice_idx], ENDS[slice_idx + 1]
    require(
        str_to_frac(data['x_interval'][0]) == left and str_to_frac(data['x_interval'][1]) == right,
        f'Slice {slice_idx}: x_interval mismatch',
    )

    mode = data['mode']
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()

    if mode == 'elementary':
        c = hc.shifted_cover((left, right, False, True))
        elem_leaves = int(sum(c.values()))
        require(elem_leaves == int(data['elem_leaves']), f'Slice {slice_idx}: elem_leaves mismatch')
        return {
            'slice_idx': slice_idx,
            'x_interval': [frac_to_str(left), frac_to_str(right)],
            'mode': 'elementary',
            'elem_leaves': elem_leaves,
            'sdp_leaves': 0,
            'elem_sub_slices': 0,
            'exact_certs': 0,
            'max_depth': int(data['tree_max_depth']),
            'sdp_depth_max': None,
            'worst_max_lhs_Q': None,
            'worst_max_lhs_float': None,
            'min_D_diag_Q': None,
            'min_D_diag_float': None,
            'sha256': digest,
            'bytes': size,
            'wall_seconds': round(time.time() - t0, 3),
        }

    require(mode == 'sdp_eriksson_fusion', f'Slice {slice_idx}: unknown mode {mode}')
    sdp_leaves = data['sdp_leaves']
    leaf_boxes = set()
    for lf in sdp_leaves:
        b = lf['box']
        key = (
            str_to_frac(b['xl']), str_to_frac(b['xr']),
            str_to_frac(b['jl']), str_to_frac(b['jh']),
            str_to_frac(b['zl']), str_to_frac(b['zh']),
            str_to_frac(b['low']), str_to_frac(b['high']),
        )
        require(key not in leaf_boxes, f'Slice {slice_idx}: duplicate leaf box {key}')
        leaf_boxes.add(key)

    # 1. Exact zero-gap branch-and-bound tree replay
    counts, matched, tree_max_d = replay_sdp_slice_tree(slice_idx, left, right, leaf_boxes)
    require(
        len(matched) == len(leaf_boxes) and set(matched) == leaf_boxes,
        f'Slice {slice_idx}: tree replay matched {len(matched)} vs {len(leaf_boxes)} stored SDP leaves',
    )
    elem_leaves = int(sum(counts.values()) - len(matched))
    require(
        elem_leaves == int(data['elem_leaves']),
        f"Slice {slice_idx}: replayed elem_leaves {elem_leaves} != stored {data['elem_leaves']}",
    )

    # 2. Full exact verification of every q+j sub-slice on every SDP leaf
    sctx, eb = get_worker_ctx_and_eb()
    elem_sub = 0
    n_certs = 0
    worst_lhs = None
    min_D = None
    max_sdp_d = 0

    for lf in sdp_leaves:
        max_sdp_d = max(max_sdp_d, int(lf['depth']))
        b = lf['box']
        xl, xr = str_to_frac(b['xl']), str_to_frac(b['xr'])
        jl, jh = str_to_frac(b['jl']), str_to_frac(b['jh'])
        zl, zh = str_to_frac(b['zl']), str_to_frac(b['zh'])
        low, high = str_to_frac(b['low']), str_to_frac(b['high'])
        qjs = lf['qj_slices']
        require(len(qjs) == len(QJ_SLICES), f'Slice {slice_idx}: expected {len(QJ_SLICES)} qj slices, got {len(qjs)}')
        for q_idx, ((exp_ql, exp_qh, exp_als), q_ent) in enumerate(zip(QJ_SLICES, qjs)):
            ql = str_to_frac(q_ent['qj_lo'])
            qh = str_to_frac(q_ent['qj_hi'])
            als = tuple(str_to_frac(a) for a in q_ent['alphas'])
            require(
                ql == exp_ql and qh == exp_qh and als == tuple(exp_als),
                f'Slice {slice_idx}: q+j partition mismatch at q_idx={q_idx}',
            )
            if q_ent['kind'] == 'elem':
                rule_s = q_ent.get('rule', '')
                require(rule_s.startswith('elem:'), f'Slice {slice_idx}: invalid elem rule {rule_s}')
                if rule_s == 'elem:m_empty':
                    area_lo, area_hi = xl * (1 - xl), xr * (1 - xr)
                    require(
                        ql + area_lo * zl > min(M_EXACT, qh + area_hi * zh),
                        f'Slice {slice_idx}: elem:m_empty invalid',
                    )
                else:
                    r3, *_ = exact_deg3_moments_offset(xl, xr, jl, jh, zl, zh, T_VAL, D_VAL, budget=qh, offset=(low, high))
                    require(r3 is not None, f'Slice {slice_idx}: elem sub-slice not killed: {rule_s}')
                elem_sub += 1
            else:
                require(q_ent['kind'] == 'sdp_exact_cert', f"Slice {slice_idx}: unknown qj kind {q_ent['kind']}")
                cert = deserialize_cert(q_ent['cert'])
                require(cert['c_frac'] == T_VAL and cert['D_frac'] == D_VAL, 'Cert T/D mismatch')
                require(
                    (cert['xl'], cert['xr'], cert['jl'], cert['jh'],
                     cert['zl'], cert['zh'], cert['low'], cert['high']) ==
                    (xl, xr, jl, jh, zl, zh, low, high),
                    'Cert box mismatch',
                )
                require(
                    cert['qj_lo'] == ql and cert['qj_hi'] == qh and tuple(cert['alphas']) == als,
                    'Cert q+j/alphas mismatch',
                )
                area_lo, area_hi = xl * (1 - xl), xr * (1 - xr)
                m_lo = ql + area_lo * zl
                m_hi = min(M_EXACT, qh + area_hi * zh)
                _, er_meta = eriksson_row_specs_and_matrix(
                    eb, T_VAL, m_lo, m_hi,
                    include=ACTIVE_FAMS, dk_grid=DK_GRID_Q, lams=LAMS_Q,
                    use_bip_theta=True, use_box_Mmax=True,
                )
                max_lhs_Q, min_D_diag_Q, _ = verify_r11_cert_exact(sctx, eb, cert, er_meta)
                require(max_lhs_Q == cert['max_lhs_Q'], f"max_lhs_Q mismatch on {cert['label']}")
                require(min_D_diag_Q == cert['min_D_diag_Q'], f"min_D_diag_Q mismatch on {cert['label']}")
                require(max_lhs_Q < 0 and min_D_diag_Q > 0, f"Sign check failed on {cert['label']}")
                if worst_lhs is None or max_lhs_Q > worst_lhs:
                    worst_lhs = max_lhs_Q
                if min_D is None or min_D_diag_Q < min_D:
                    min_D = min_D_diag_Q
                n_certs += 1

    require(
        n_certs == int(data['exact_cert_count']),
        f"Slice {slice_idx}: cert count {n_certs} != stored {data['exact_cert_count']}",
    )
    return {
        'slice_idx': slice_idx,
        'x_interval': [frac_to_str(left), frac_to_str(right)],
        'mode': 'sdp_eriksson_fusion',
        'elem_leaves': elem_leaves,
        'sdp_leaves': len(sdp_leaves),
        'elem_sub_slices': elem_sub,
        'exact_certs': n_certs,
        'max_depth': int(tree_max_d),
        'sdp_depth_max': max_sdp_d,
        'worst_max_lhs_Q': frac_to_str(worst_lhs),
        'worst_max_lhs_float': float(worst_lhs),
        'min_D_diag_Q': frac_to_str(min_D),
        'min_D_diag_float': float(min_D),
        'sha256': digest,
        'bytes': size,
        'wall_seconds': round(time.time() - t0, 3),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description='Independent 64/64 exact verifier for Erdos #128 Round 11 (241/10000)')
    ap.add_argument('--certs-dir', type=Path, default=HERE / 'certs_482')
    ap.add_argument('--workers', type=int, default=6)
    ap.add_argument('--receipt', type=Path, default=HERE / 'verification_receipt_241_10000.json')
    ap.add_argument('--single-slice', type=Path, default=None, help='Verify a single slice file (used for negative mutation test)')
    args = ap.parse_args()

    if args.single_slice is not None:
        with gzip.open(args.single_slice, 'rb') as f:
            d = json.loads(f.read().decode('utf-8'))
        res = verify_one_slice((int(d['slice_idx']), str(args.single_slice)))
        print(f"[SINGLE-SLICE PASS] slice {res['slice_idx']:02d}: certs={res['exact_certs']} worst={res['worst_max_lhs_float']}", flush=True)
        return

    t0 = time.time()
    print(f'=== INDEPENDENT 64/64 EXACT VERIFICATION AT T = {T_VAL} = {float(T_VAL):.6f} (D = {D_VAL}) | __debug__={__debug__} ===', flush=True)

    # 1. Exact parameter inequalities
    p_d = D_VAL * (HALF - D_VAL) / 2 + 2 * max(F(0), F(3, 8) - D_VAL) ** 2
    require(p_d == F(4817203, 200000000) and p_d < T_VAL, f'P(D)={p_d} >= T={T_VAL}')
    require(T_VAL - p_d == F(2797, 200000000), f'Unexpected margin T - P(D) = {T_VAL - p_d}')
    x_le_third_j = 4 * T_VAL * (F(2, 3) ** 2)
    require(x_le_third_j == F(241, 5625) and x_le_third_j > I, f'4T(2/3)^2={x_le_third_j} <= I={I}')
    require(x_le_third_j - I == F(77, 264375), f'Unexpected x<=1/3 margin {x_le_third_j - I}')
    require(2 * M > 8 * T_VAL, '2M <= 8T')
    print(f'[1/4] Parameter thresholds PASS: P(D)={p_d} < T (margin {T_VAL-p_d}), 4T(2/3)^2={x_le_third_j} > I (margin {x_le_third_j-I})', flush=True)

    # 2. Structural foundations & dense branch + boundary_482.json check
    t_b = time.time()
    require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    hc.local_identities()
    hc.graph_checks()
    hc.andrasfai_three()
    hc.pentagon_pairs()

    dense_slice_counts = Counter()
    for s_i in range(64):
        c = hc.shifted_cover((ENDS[s_i], ENDS[s_i + 1], True, True))
        dense_slice_counts.update(c)
    dense_slice_leaves = int(sum(dense_slice_counts.values()))
    dense_total_leaves = dense_slice_leaves + 1

    b_path = args.certs_dir / 'boundary_482.json'
    b_sha = sha256_file(b_path)
    b_data = json.loads(b_path.read_text(encoding='utf-8'))
    require(b_data.get('certified') is True and b_data.get('verified_zero_float') is True, 'boundary_482.json invalid')
    require(int(b_data['dense_branch']['dense_slice_leaves']) == dense_slice_leaves, 'dense_slice_leaves mismatch')
    require(int(b_data['dense_branch']['dense_total_leaves_including_x_le_1_3']) == dense_total_leaves, 'dense_total_leaves mismatch')
    require(int(b_data['dense_branch']['survivors']) == 0, 'dense survivors != 0')
    print(
        f'[2/4] Foundations + boundary_482.json + Dense branch PASS ({time.time()-t_b:.2f}s): '
        f'{dense_slice_leaves} slice leaves ({dense_total_leaves} total with x<=1/3), 0 survivors, sha256={b_sha[:16]}...',
        flush=True,
    )

    # 3. Verify all 64 slices in parallel (heaviest SDP slices scheduled first for optimal load balance)
    jobs = [(i, str(args.certs_dir / f'slice_{i:02d}.json.gz')) for i in range(64)]
    for i, p_str in jobs:
        require(Path(p_str).is_file(), f'Missing slice file: {p_str}')
    jobs_sorted = sorted(jobs, key=lambda x: Path(x[1]).stat().st_size, reverse=True)

    results = {}
    t_s = time.time()
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(verify_one_slice, j): j[0] for j in jobs_sorted}
        done_cnt = 0
        for fut in as_completed(futs):
            res = fut.result()
            s_i = res['slice_idx']
            results[s_i] = res
            done_cnt += 1
            if res['mode'] == 'sdp_eriksson_fusion':
                print(
                    f"  [{done_cnt:2d}/64 PASS] slice {s_i:02d} (SDP)  | elem={res['elem_leaves']:3d} "
                    f"sdp={res['sdp_leaves']:2d} sub_elem={res['elem_sub_slices']:3d} certs={res['exact_certs']:3d} | "
                    f"max_d={res['max_depth']:2d} worst={res['worst_max_lhs_float']:+.3e} ({res['wall_seconds']:.1f}s)",
                    flush=True,
                )
            elif done_cnt % 10 == 0 or done_cnt == 64:
                print(f"  [{done_cnt:2d}/64 PASS] slice {s_i:02d} (ELEM) | elem={res['elem_leaves']:3d} ({res['wall_seconds']:.2f}s)", flush=True)

    ordered = [results[i] for i in range(64)]
    tot_elem_leaves = sum(r['elem_leaves'] for r in ordered)
    tot_sdp_leaves = sum(r['sdp_leaves'] for r in ordered)
    tot_elem_sub = sum(r['elem_sub_slices'] for r in ordered)
    tot_certs = sum(r['exact_certs'] for r in ordered)
    tot_bytes = sum(r['bytes'] for r in ordered)
    max_tree_depth = max(r['max_depth'] for r in ordered)
    max_sdp_depth = max(r['sdp_depth_max'] for r in ordered if r['sdp_depth_max'] is not None)
    worst_Q = max(F(r['worst_max_lhs_Q']) for r in ordered if r['worst_max_lhs_Q'] is not None)
    min_D_Q = min(F(r['min_D_diag_Q']) for r in ordered if r['min_D_diag_Q'] is not None)
    require(worst_Q < 0 and min_D_Q > 0, 'Global sign verification failed')

    dt_tot = time.time() - t0
    receipt = {
        'schema_version': 'erdos128-r11-verification-receipt-v1',
        'status': 'PASS',
        'timestamp_utc': datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
        'python_version': sys.version.split()[0],
        'python_optimize': not __debug__,
        'workers': args.workers,
        'wall_seconds': round(dt_tot, 2),
        'parameters': {
            'T': frac_to_str(T_VAL),
            'T_float': float(T_VAL),
            'D': frac_to_str(D_VAL),
            'D_float': float(D_VAL),
            'P_D': frac_to_str(p_d),
            'P_D_margin': frac_to_str(T_VAL - p_d),
            'x_le_1_3_lhs': frac_to_str(x_le_third_j),
            'x_le_1_3_margin': frac_to_str(x_le_third_j - I),
            'I': frac_to_str(I),
            'M': frac_to_str(M),
            'start_depth': START_DEPTH,
            'round_D': 10**8,
        },
        'boundary': {
            'file': 'boundary_482.json',
            'sha256': b_sha,
            'bytes': b_path.stat().st_size,
            'dense_slice_leaves': dense_slice_leaves,
            'dense_total_leaves_including_x_le_1_3': dense_total_leaves,
            'dense_slice_rule_counts': dict(sorted(dense_slice_counts.items())),
        },
        'general_branch': {
            'slices_verified': 64,
            'elementary_slices': [r['slice_idx'] for r in ordered if r['mode'] == 'elementary'],
            'sdp_slices': [r['slice_idx'] for r in ordered if r['mode'] == 'sdp_eriksson_fusion'],
            'total_general_slice_leaves': tot_elem_leaves + tot_sdp_leaves,
            'total_general_leaves_including_x_le_1_3': tot_elem_leaves + tot_sdp_leaves + 1,
            'elem_leaves': tot_elem_leaves,
            'sdp_leaves': tot_sdp_leaves,
            'elem_sub_slices': tot_elem_sub,
            'exact_certs': tot_certs,
            'max_tree_depth': max_tree_depth,
            'max_sdp_depth': max_sdp_depth,
            'worst_max_lhs_Q': frac_to_str(worst_Q),
            'worst_max_lhs_float': float(worst_Q),
            'min_D_diag_Q': frac_to_str(min_D_Q),
            'min_D_diag_float': float(min_D_Q),
            'total_slice_bytes': tot_bytes,
        },
        'per_slice': ordered,
    }
    args.receipt.write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
    print(
        f'[3/4] All 64/64 slices verified ({time.time()-t_s:.1f}s): '
        f'elem_leaves={tot_elem_leaves}, sdp_leaves={tot_sdp_leaves}, '
        f'sub_elem={tot_elem_sub}, exact_certs={tot_certs}/{tot_certs}',
        flush=True,
    )
    print(
        f'[4/4] Global exact bounds: worst_max_lhs_Q={float(worst_Q):+.6e} < 0 | '
        f'min_D_diag_Q={min_D_Q} ({float(min_D_Q):.6e} > 0) | max_tree_depth={max_tree_depth} (max_sdp_depth={max_sdp_depth})',
        flush=True,
    )
    print(f'=== RECEIPT WRITTEN TO {args.receipt} ({dt_tot:.2f}s total) ===', flush=True)


if __name__ == '__main__':
    main()
