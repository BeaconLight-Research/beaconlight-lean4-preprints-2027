#!/usr/bin/env python3
"""
Erdős Problem #128 — Round 11 Full 64-Slice Exact Zero-Float Certification Runner
=================================================================================
Target threshold: T = 482/20000 = 241/10000 = 0.024100
BCL degree cap:   D = 3701/10000 = 0.370100 (F(D) = 4817203/200000000 < T)
Branch-and-bound: start_depth = 4, max_depth = 14, 64 slices on x in [1/3, 1/2]

Explicit Attribution:
  Fuses exact rational degree-5 lifted inequalities from Lluis Eriksson
  (Record: ARR-2026-29E9M584AC9CT82C, MIT License,
   https://github.com/lluiseriksson/erdos128-matching-intersection)
  — specifically Theorem 3 (Generalized Asymmetric Diamond), Theorem 4
  (Bipartite Asymmetric Diamond tightening), Corollary 1 (Bipartite Simple
  Vise), and 2-seed Max-Cut optimality inequalities — into our 3-colored N=5
  continuous branch-and-bound + exact rational Cholesky SDP certification
  framework.

Features:
  - 100% ZERO-FLOAT exact rational verification (fractions.Fraction + int64 Cholesky)
  - Persists boundary certificates (x <= 1/3 + Dense branch m >= M, 159 slice leaves)
    to certs_482/boundary_482.json
  - Persists per-slice exact rational certificate checkpoints to
    certs_482/slice_XX.json.gz (atomic write + SHA-256 digest)
  - Atomic JSON progress manifest (progress_482.json) for 100% resumability
  - Multi-host shardable via --slices (e.g. worker-a: 20-45 on 6 workers; worker-b: 0-19,46-63)
  - Standalone zero-float re-verification via --reverify <slice_XX.json.gz>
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
import socket
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from datetime import datetime, timezone
from fractions import Fraction as F
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import hard_certificate_v2 as hc
from certificate import HALF, I, M
from certify_3col_n5_round7_universal_489 import QJ_SLICES, M_EXACT
from eriksson_exact import DK_GRID_Q, LAMS_Q, eriksson_row_specs_and_matrix
from test_hard_slices import (
    ACTIVE_FAMS,
    get_worker_ctx_and_eb,
    solve_and_certify_r11,
    verify_r11_cert_exact,
)

T_VAL = F(482, 20000)   # 241/10000 = 0.024100
D_VAL = F(3701, 10000)  # 0.370100; F(D) = 4817203/200000000 < 241/10000
START_DEPTH = 4
MAX_DEPTH = 14
ENDS = [F(1, 3) + F(i, 384) for i in range(65)]

# Purely elementary slices at T=241/10000, D=3701/10000 (verified dynamically too)
KNOWN_ELEM_SLICES = set(range(0, 12)) | set(range(43, 64))

# Hardest-first global priority order (center core 24..36 hardest, then 16..23, 37..48, 0..15, 49..63)
HARDEST_ORDER = (
    [29, 28, 30, 27, 26, 25, 24, 31, 32, 33, 34, 35, 36]
    + [23, 22, 21, 20, 19, 18, 17, 16]
    + [37, 38, 39, 40, 41, 42]
    + [15, 14, 13, 12]
    + [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
    + list(range(43, 64))
)
HARDEST_RANK = {s: idx for idx, s in enumerate(HARDEST_ORDER)}

ATTRIBUTION_META = {
    'upstream_author': 'Lluis Eriksson',
    'record_id': 'ARR-2026-29E9M584AC9CT82C',
    'repository': 'https://github.com/lluiseriksson/erdos128-matching-intersection',
    'license': 'MIT',
    'fused_components': [
        'Theorem 3 (Generalized Asymmetric Diamond — SW2 general 2-seed sets)',
        'Theorem 4 (Bipartite Asymmetric Diamond tightening — E2 bipartite 2-seed sets with box M_max)',
        'Corollary 1 (Bipartite Simple Vise — 2-seed x 1-vertex extensions)',
        '2-seed Max-Cut optimality inequalities (rU + rD - 2(q+j) >= 0 x 1-vertex extensions)',
    ],
    'framework': '3-colored N=5 flag-algebra continuous branch-and-bound + exact zero-float rational Cholesky verification',
}


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')


def frac_to_str(x: F) -> str:
    return f'{x.numerator}/{x.denominator}' if x.denominator != 1 else str(x.numerator)


def str_to_frac(s: str) -> F:
    return F(s)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def atomic_write_json(path: Path, payload: dict) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f'.{path.name}.tmp.{os.getpid()}'
    data = json.dumps(payload, indent=2, sort_keys=False).encode('utf-8')
    with open(tmp, 'wb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    digest = hashlib.sha256(data).hexdigest()
    os.replace(tmp, path)
    return digest


def atomic_write_json_gz(path: Path, payload: dict) -> tuple[str, int]:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f'.{path.name}.tmp.{os.getpid()}'
    raw = json.dumps(payload, separators=(',', ':')).encode('utf-8')
    with gzip.open(tmp, 'wb', compresslevel=6) as f:
        f.write(raw)
    with open(tmp, 'rb') as f:
        os.fsync(f.fileno())
    digest = sha256_file(tmp)
    size = tmp.stat().st_size
    os.replace(tmp, path)
    return digest, size


def sparse_frac_encode(lst) -> dict:
    return {
        'len': len(lst),
        'nz': [[i, frac_to_str(v)] for i, v in enumerate(lst) if v != 0],
    }


def sparse_frac_decode(obj: dict) -> list[F]:
    out = [F(0)] * int(obj['len'])
    for i, s in obj['nz']:
        out[int(i)] = str_to_frac(s)
    return out


def serialize_cert(cert: dict) -> dict:
    return {
        'label': cert['label'],
        'c_frac': frac_to_str(cert['c_frac']),
        'D_frac': frac_to_str(cert['D_frac']),
        'xl': frac_to_str(cert['xl']),
        'xr': frac_to_str(cert['xr']),
        'jl': frac_to_str(cert['jl']),
        'jh': frac_to_str(cert['jh']),
        'zl': frac_to_str(cert['zl']),
        'zh': frac_to_str(cert['zh']),
        'low': frac_to_str(cert['low']),
        'high': frac_to_str(cert['high']),
        'qj_lo': frac_to_str(cert['qj_lo']),
        'qj_hi': frac_to_str(cert['qj_hi']),
        'alphas': [frac_to_str(a) for a in cert['alphas']],
        'round_D': int(cert['round_D']),
        'lam_Q_sparse': sparse_frac_encode(cert['lam_Q']),
        'mu_Q_sparse': sparse_frac_encode(cert['mu_Q']),
        'eta_Q_sparse': sparse_frac_encode(cert['eta_Q']),
        # Exact lower-triangular integer Cholesky rows (strict upper triangle is identically 0)
        'L_int_tril': [
            [[int(v) for v in row[:i + 1]] for i, row in enumerate(L_mat.tolist())]
            for L_mat in cert['L_int_list']
        ],
        'max_lhs_Q': frac_to_str(cert['max_lhs_Q']),
        'max_lhs_float': float(cert['max_lhs_Q']),
        'min_D_diag_Q': frac_to_str(cert['min_D_diag_Q']),
        'min_D_diag_float': float(cert['min_D_diag_Q']),
    }


def deserialize_cert(sc: dict) -> dict:
    L_int_list = []
    for tril in sc['L_int_tril']:
        k = len(tril)
        mat = np.zeros((k, k), dtype=np.int64)
        for i, row in enumerate(tril):
            for j, val in enumerate(row):
                mat[i, j] = int(val)
        L_int_list.append(mat)
    return {
        'label': sc['label'],
        'c_frac': str_to_frac(sc['c_frac']),
        'D_frac': str_to_frac(sc['D_frac']),
        'xl': str_to_frac(sc['xl']),
        'xr': str_to_frac(sc['xr']),
        'jl': str_to_frac(sc['jl']),
        'jh': str_to_frac(sc['jh']),
        'zl': str_to_frac(sc['zl']),
        'zh': str_to_frac(sc['zh']),
        'low': str_to_frac(sc['low']),
        'high': str_to_frac(sc['high']),
        'qj_lo': str_to_frac(sc['qj_lo']),
        'qj_hi': str_to_frac(sc['qj_hi']),
        'alphas': tuple(str_to_frac(a) for a in sc['alphas']),
        'round_D': int(sc['round_D']),
        'lam_Q': sparse_frac_decode(sc['lam_Q_sparse']),
        'mu_Q': sparse_frac_decode(sc['mu_Q_sparse']),
        'eta_Q': sparse_frac_decode(sc['eta_Q_sparse']),
        'L_int_list': L_int_list,
        'max_lhs_Q': str_to_frac(sc['max_lhs_Q']),
        'min_D_diag_Q': str_to_frac(sc['min_D_diag_Q']),
    }


def certify_boundary(certs_dir: Path) -> tuple[dict, str]:
    """Run & persist exact zero-float boundary certificates (x <= 1/3 + Dense branch m >= M)."""
    t0 = time.time()
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()

    # 1. Exact BCL degree cap check: F(D) < T
    F_D = D_VAL * (HALF - D_VAL) / 2 + 2 * max(F(0), F(3, 8) - D_VAL) ** 2
    if not (F_D < T_VAL):
        raise ArithmeticError(f'BCL degree cap F(D)={F_D} >= T={T_VAL}')

    # 2. Exact x <= 1/3 elementary kill: 4 * T * (2/3)^2 > I
    lhs_x13 = 4 * T_VAL * (F(2, 3) ** 2)
    margin_x13 = lhs_x13 - I
    if not (lhs_x13 > I):
        raise ArithmeticError(f'x <= 1/3 kill failed: {lhs_x13} <= {I}')

    # 3. Local identities & finite-graph exact checks
    hc.local_identities()
    hc.graph_checks()

    # 4. Dense branch (m >= M) across all 64 slices x in [1/3, 1/2]
    t_dense = time.time()
    dense_slice_counts = Counter()
    per_slice_dense = []
    for s_i in range(64):
        l, r = ENDS[s_i], ENDS[s_i + 1]
        c = hc.shifted_cover((l, r, True, True))
        dense_slice_counts.update(c)
        per_slice_dense.append({
            'slice_idx': s_i,
            'x_interval': [frac_to_str(l), frac_to_str(r)],
            'leaves': int(sum(c.values())),
            'rules': dict(sorted(c.items())),
        })
    dt_dense = time.time() - t_dense

    dense_slice_leaves = int(sum(dense_slice_counts.values()))
    dense_total_counts = Counter({'budget': 1})
    dense_total_counts.update(dense_slice_counts)
    dense_total_leaves = int(sum(dense_total_counts.values()))

    boundary = {
        'schema_version': 'erdos128-r11-boundary-v1',
        'certified': True,
        'verified_zero_float': True,
        'timestamp_utc': utc_now(),
        'host': socket.gethostname(),
        'attribution': ATTRIBUTION_META,
        'parameters': {
            'T': frac_to_str(T_VAL),
            'T_float': float(T_VAL),
            'D': frac_to_str(D_VAL),
            'D_float': float(D_VAL),
            'I': frac_to_str(I),
            'M': frac_to_str(M),
            'start_depth': START_DEPTH,
            'max_depth': MAX_DEPTH,
        },
        'bcl_degree_cap': {
            'F_D': frac_to_str(F_D),
            'F_D_float': float(F_D),
            'T': frac_to_str(T_VAL),
            'margin': frac_to_str(T_VAL - F_D),
            'margin_float': float(T_VAL - F_D),
            'passed': True,
        },
        'x_le_one_third': {
            'formula': '4 * T * (2/3)^2 > I',
            'lhs': frac_to_str(lhs_x13),
            'lhs_float': float(lhs_x13),
            'rhs_I': frac_to_str(I),
            'rhs_I_float': float(I),
            'margin': frac_to_str(margin_x13),
            'margin_float': float(margin_x13),
            'passed': True,
        },
        'elementary_lemmas': {
            'local_identities': 'PASS',
            'graph_checks': 'PASS',
        },
        'dense_branch': {
            'condition': 'm >= M = 1/4',
            'slices_covered': 64,
            'dense_slice_leaves': dense_slice_leaves,
            'dense_total_leaves_including_x_le_1_3': dense_total_leaves,
            'survivors': 0,
            'slice_rule_counts': dict(sorted(dense_slice_counts.items())),
            'total_rule_counts': dict(sorted(dense_total_counts.items())),
            'wall_seconds': round(dt_dense, 4),
            'passed': True,
            'per_slice': per_slice_dense,
        },
        'total_wall_seconds': round(time.time() - t0, 4),
    }

    out_path = certs_dir / 'boundary_482.json'
    digest = atomic_write_json(out_path, boundary)
    return boundary, digest


def try_pure_elementary_slice(l0: F, r0: F, max_nodes: int = 4000, max_depth: int = 30):
    """Attempt 100% pure-Fraction elementary kill before invoking SDP machinery."""
    counts = Counter()
    nodes = [0]
    aborted = [False]
    max_d = [0]
    budget = I

    def visit(l, r, low, high, z, Z, depth):
        if aborted[0]:
            return
        nodes[0] += 1
        if depth > max_d[0]:
            max_d[0] = depth
        if nodes[0] > max_nodes or depth > max_depth:
            aborted[0] = True
            return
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
        widths = (6 * (r - l), 70 * (high - low), Z - z)
        axis = 0 if r == HALF else widths.index(max(widths))
        box = [l, r, low, high, z, Z]
        i = 2 * axis
        mid = (box[i] + box[i + 1]) / 2
        for end in (1, 0):
            child = box.copy()
            child[i + end] = mid
            visit(*child, depth + 1)

    visit(l0, r0, -T_VAL, r0 * budget / (1 - r0) - T_VAL, F(0), F(1), 0)
    return (not aborted[0]), counts, max_d[0]


def inspect_existing_checkpoint(path: Path, expected_slice_idx: int) -> dict | None:
    """Validate an existing slice_XX.json.gz checkpoint and return its summary dict if valid."""
    if not path.exists():
        return None
    try:
        digest = sha256_file(path)
        size = path.stat().st_size
        with gzip.open(path, 'rb') as f:
            data = json.loads(f.read().decode('utf-8'))
        if (
            data.get('certified') is True
            and data.get('verified_zero_float') is True
            and data.get('slice_idx') == expected_slice_idx
            and data.get('T') == frac_to_str(T_VAL)
            and data.get('D') == frac_to_str(D_VAL)
        ):
            return {
                'slice_idx': expected_slice_idx,
                'x_interval': data['x_interval'],
                'mode': data['mode'],
                'elem_leaves': int(data['elem_leaves']),
                'sdp_leaf_count': int(data['sdp_leaf_count']),
                'exact_cert_count': int(data['exact_cert_count']),
                'tree_max_depth': int(data['tree_max_depth']),
                'sdp_depth_min': min(data['sdp_depths']) if data.get('sdp_depths') else None,
                'sdp_depth_max': max(data['sdp_depths']) if data.get('sdp_depths') else None,
                'worst_max_lhs_Q': data.get('worst_max_lhs_Q'),
                'worst_max_lhs_float': data.get('worst_max_lhs_float'),
                'min_D_diag_Q': data.get('min_D_diag_Q'),
                'min_D_diag_float': data.get('min_D_diag_float'),
                'wall_seconds': float(data.get('wall_seconds', 0.0)),
                'file': path.name,
                'bytes': size,
                'sha256': digest,
                'host': data.get('host', 'unknown'),
                'timestamp_utc': data.get('timestamp_utc', ''),
                'reused': True,
            }
    except Exception:
        return None
    return None


def certify_slice_worker(job):
    slice_idx, certs_dir_str = job
    certs_dir = Path(certs_dir_str)
    out_path = certs_dir / f'slice_{slice_idx:02d}.json.gz'

    existing = inspect_existing_checkpoint(out_path, slice_idx)
    if existing is not None:
        return existing

    left, right = ENDS[slice_idx], ENDS[slice_idx + 1]
    hc.T = T_VAL
    hc.D = D_VAL
    hc.lower_q.cache_clear()
    t_slice = time.time()

    # Step 1: Try pure zero-float elementary cover first (instant on 33/64 slices!)
    ok_elem, elem_counts, elem_max_d = try_pure_elementary_slice(left, right)
    if ok_elem:
        canon_counts = hc.shifted_cover((left, right, False, True))
        dt = time.time() - t_slice
        payload = {
            'schema_version': 'erdos128-r11-eriksson-fusion-v1',
            'certified': True,
            'verified_zero_float': True,
            'timestamp_utc': utc_now(),
            'host': socket.gethostname(),
            'attribution': ATTRIBUTION_META,
            'T': frac_to_str(T_VAL),
            'D': frac_to_str(D_VAL),
            'slice_idx': slice_idx,
            'x_interval': [frac_to_str(left), frac_to_str(right)],
            'mode': 'elementary',
            'start_depth': START_DEPTH,
            'max_depth': MAX_DEPTH,
            'counts': dict(sorted(canon_counts.items())),
            'elem_leaves': int(sum(canon_counts.values())),
            'sdp_leaf_count': 0,
            'exact_cert_count': 0,
            'tree_max_depth': int(elem_max_d),
            'sdp_depths': [],
            'worst_max_lhs_Q': None,
            'worst_max_lhs_float': None,
            'min_D_diag_Q': None,
            'min_D_diag_float': None,
            'wall_seconds': round(dt, 4),
            'sdp_leaves': [],
        }
        digest, size = atomic_write_json_gz(out_path, payload)
        return {
            'slice_idx': slice_idx,
            'x_interval': payload['x_interval'],
            'mode': 'elementary',
            'elem_leaves': payload['elem_leaves'],
            'sdp_leaf_count': 0,
            'exact_cert_count': 0,
            'tree_max_depth': payload['tree_max_depth'],
            'sdp_depth_min': None,
            'sdp_depth_max': None,
            'worst_max_lhs_Q': None,
            'worst_max_lhs_float': None,
            'min_D_diag_Q': None,
            'min_D_diag_float': None,
            'wall_seconds': payload['wall_seconds'],
            'file': out_path.name,
            'bytes': size,
            'sha256': digest,
            'host': payload['host'],
            'timestamp_utc': payload['timestamp_utc'],
            'reused': False,
        }

    # Step 2: Full Round 11 Eriksson-Fusion SDP branch-and-bound + exact rational verification
    sctx, eb = get_worker_ctx_and_eb()
    budget = I
    counts = Counter()
    sdp_depths = []
    sdp_leaves_ser = []
    worst_lhs = None
    min_D_diag = None
    n_certs = 0
    max_depth_hit = 0

    def visit(l, r, low, high, z, Z, depth):
        nonlocal worst_lhs, min_D_diag, n_certs, max_depth_hit
        if depth > max_depth_hit:
            max_depth_hit = depth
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

        if depth >= START_DEPTH:
            leaf_qj_entries = []
            leaf_certs = []
            all_ok = True
            for q_idx, (ql, qh, alphas) in enumerate(QJ_SLICES):
                lbl = f'r11_482_s{slice_idx:02d}_d{depth}_l{len(sdp_leaves_ser)}_q{q_idx}'
                res, sv, dt_q, st = solve_and_certify_r11(
                    sctx, eb, lbl, T_VAL, D_VAL, l, r, j, J, z, Z, low, high, ql, qh, alphas
                )
                if res is None:
                    all_ok = False
                    break
                if isinstance(res, dict):
                    leaf_certs.append(res)
                    leaf_qj_entries.append({
                        'q_idx': q_idx,
                        'qj_lo': frac_to_str(ql),
                        'qj_hi': frac_to_str(qh),
                        'alphas': [frac_to_str(a) for a in alphas],
                        'kind': 'sdp_exact_cert',
                        'cert': serialize_cert(res),
                    })
                else:
                    leaf_qj_entries.append({
                        'q_idx': q_idx,
                        'qj_lo': frac_to_str(ql),
                        'qj_hi': frac_to_str(qh),
                        'alphas': [frac_to_str(a) for a in alphas],
                        'kind': 'elem',
                        'rule': str(res),
                    })
            if all_ok:
                counts['SDP_EXACT'] += 1
                sdp_depths.append(depth)
                n_certs += len(leaf_certs)
                for rc in leaf_certs:
                    wl = rc['max_lhs_Q']
                    md = rc['min_D_diag_Q']
                    if worst_lhs is None or wl > worst_lhs:
                        worst_lhs = wl
                    if min_D_diag is None or md < min_D_diag:
                        min_D_diag = md
                sdp_leaves_ser.append({
                    'leaf_idx': len(sdp_leaves_ser),
                    'depth': depth,
                    'box': {
                        'xl': frac_to_str(l),
                        'xr': frac_to_str(r),
                        'jl': frac_to_str(j),
                        'jh': frac_to_str(J),
                        'zl': frac_to_str(z),
                        'zh': frac_to_str(Z),
                        'low': frac_to_str(low),
                        'high': frac_to_str(high),
                    },
                    'qj_slices': leaf_qj_entries,
                })
                if counts['SDP_EXACT'] % 5 == 0:
                    print(
                        f'  [s{slice_idx:02d}] {counts["SDP_EXACT"]} sdp_leaves '
                        f'(certs={n_certs}, max_d={max_depth_hit}, t={time.time()-t_slice:.0f}s)',
                        flush=True,
                    )
                return

        if depth >= MAX_DEPTH:
            raise RuntimeError(
                f'MAX_DEPTH {MAX_DEPTH} hit on slice {slice_idx}: '
                f'x=[{float(l):.5f},{float(r):.5f}] '
                f'off=[{float(low):+.5f},{float(high):+.5f}] '
                f'z=[{float(z):.5f},{float(Z):.5f}]'
            )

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
    dt = time.time() - t_slice
    n_sdp = counts['SDP_EXACT']
    elem_leaves = int(sum(counts.values()) - n_sdp)

    payload = {
        'schema_version': 'erdos128-r11-eriksson-fusion-v1',
        'certified': True,
        'verified_zero_float': True,
        'timestamp_utc': utc_now(),
        'host': socket.gethostname(),
        'attribution': ATTRIBUTION_META,
        'T': frac_to_str(T_VAL),
        'D': frac_to_str(D_VAL),
        'slice_idx': slice_idx,
        'x_interval': [frac_to_str(left), frac_to_str(right)],
        'mode': 'sdp_eriksson_fusion',
        'start_depth': START_DEPTH,
        'max_depth': MAX_DEPTH,
        'eriksson_config': {
            'include': list(ACTIVE_FAMS),
            'dk_grid': [[frac_to_str(d), frac_to_str(k)] for d, k in DK_GRID_Q],
            'lams': [frac_to_str(x) for x in LAMS_Q],
            'use_bip_theta': True,
            'use_box_Mmax': True,
        },
        'counts': dict(sorted(counts.items())),
        'elem_leaves': elem_leaves,
        'sdp_leaf_count': int(n_sdp),
        'exact_cert_count': int(n_certs),
        'tree_max_depth': int(max_depth_hit),
        'sdp_depths': sdp_depths,
        'worst_max_lhs_Q': frac_to_str(worst_lhs) if worst_lhs is not None else None,
        'worst_max_lhs_float': float(worst_lhs) if worst_lhs is not None else None,
        'min_D_diag_Q': frac_to_str(min_D_diag) if min_D_diag is not None else None,
        'min_D_diag_float': float(min_D_diag) if min_D_diag is not None else None,
        'wall_seconds': round(dt, 4),
        'sdp_leaves': sdp_leaves_ser,
    }
    digest, size = atomic_write_json_gz(out_path, payload)

    # Read-back integrity sanity check
    chk = inspect_existing_checkpoint(out_path, slice_idx)
    if chk is None or chk['sha256'] != digest:
        raise IOError(f'Checkpoint read-back integrity failed for {out_path}')
    chk['reused'] = False
    return chk


def reverify_slice_file(path: Path) -> None:
    """Independent zero-float re-verification of a persisted slice_XX.json.gz file."""
    t0 = time.time()
    digest = sha256_file(path)
    with gzip.open(path, 'rb') as f:
        data = json.loads(f.read().decode('utf-8'))
    s_i = int(data['slice_idx'])
    mode = data['mode']
    hc.T = str_to_frac(data['T'])
    hc.D = str_to_frac(data['D'])
    hc.lower_q.cache_clear()
    print(f'[REVERIFY] {path.name} (slice {s_i:02d}, mode={mode}, sha256={digest[:16]}...)', flush=True)

    if mode == 'elementary':
        l, r = str_to_frac(data['x_interval'][0]), str_to_frac(data['x_interval'][1])
        c = hc.shifted_cover((l, r, False, True))
        if not (sum(c.values()) == data['elem_leaves']): raise AssertionError('Elementary leaf count mismatch!')
        print(f'  [PASS] Elementary zero-float cover re-verified ({sum(c.values())} leaves, {time.time()-t0:.2f}s)', flush=True)
        return

    sctx, eb = get_worker_ctx_and_eb()
    n_verified = 0
    worst_lhs = None
    for leaf in data['sdp_leaves']:
        for q_ent in leaf['qj_slices']:
            if q_ent['kind'] != 'sdp_exact_cert':
                continue
            cert = deserialize_cert(q_ent['cert'])
            xl, xr = cert['xl'], cert['xr']
            area_lo, area_hi = xl * (1 - xl), xr * (1 - xr)
            m_lo = cert['qj_lo'] + area_lo * cert['zl']
            m_hi = min(M_EXACT, cert['qj_hi'] + area_hi * cert['zh'])
            _, er_meta = eriksson_row_specs_and_matrix(
                eb, cert['c_frac'], m_lo, m_hi,
                include=ACTIVE_FAMS, dk_grid=DK_GRID_Q, lams=LAMS_Q,
                use_bip_theta=True, use_box_Mmax=True,
            )
            max_lhs_Q, min_D_diag_Q, _ = verify_r11_cert_exact(sctx, eb, cert, er_meta)
            if not (max_lhs_Q == cert['max_lhs_Q']): raise AssertionError(f'max_lhs_Q mismatch on {cert["label"]}')
            if not (min_D_diag_Q == cert['min_D_diag_Q']): raise AssertionError(f'min_D_diag_Q mismatch on {cert["label"]}')
            if not (max_lhs_Q < 0 and min_D_diag_Q > 0): raise AssertionError('Assertion failed')
            if worst_lhs is None or max_lhs_Q > worst_lhs:
                worst_lhs = max_lhs_Q
            n_verified += 1
    if not (n_verified == data['exact_cert_count']): raise AssertionError(f'Cert count mismatch: {n_verified} vs {data["exact_cert_count"]}')
    print(
        f'  [PASS] Re-verified {n_verified}/{data["exact_cert_count"]} exact zero-float SDP certs '
        f'(worst_lhs_Q={float(worst_lhs):+.3e} < 0, {time.time()-t0:.2f}s)',
        flush=True,
    )


def parse_slice_spec(spec: str) -> list[int]:
    if spec.strip().lower() == 'all':
        return list(range(64))
    out = set()
    for part in spec.split(','):
        part = part.strip()
        if not part:
            continue
        if '-' in part:
            a, b = part.split('-', 1)
            for v in range(int(a), int(b) + 1):
                if not (0 <= v <= 63):
                    raise ValueError(f'Slice index out of range 0..63: {v}')
                out.add(v)
        else:
            v = int(part)
            if not (0 <= v <= 63):
                raise ValueError(f'Slice index out of range 0..63: {v}')
            out.add(v)
    return sorted(out)


def write_manifest(manifest_path: Path, certs_dir: Path, assigned_slices: list[int],
                   workers: int, boundary_summary: dict | None, boundary_sha: str | None,
                   slice_records: dict[int, dict], failed_slices: dict[int, str],
                   started_utc: str, started_ts: float, status: str) -> None:
    # Also scan certs_dir for any checkpoints from sibling fleet nodes
    all_present = dict(slice_records)
    for i in range(64):
        if i not in all_present:
            p = certs_dir / f'slice_{i:02d}.json.gz'
            if p.exists():
                chk = inspect_existing_checkpoint(p, i)
                if chk is not None:
                    all_present[i] = chk

    assigned_done = [i for i in assigned_slices if i in all_present]
    assigned_remaining = [i for i in assigned_slices if i not in all_present]
    total_sdp_leaves = sum(r['sdp_leaf_count'] for r in all_present.values())
    total_exact_certs = sum(r['exact_cert_count'] for r in all_present.values())
    total_elem_leaves = sum(r['elem_leaves'] for r in all_present.values())
    worst_list = [F(r['worst_max_lhs_Q']) for r in all_present.values() if r.get('worst_max_lhs_Q') is not None]
    min_d_list = [F(r['min_D_diag_Q']) for r in all_present.values() if r.get('min_D_diag_Q') is not None]

    manifest = {
        'schema_version': 'erdos128-r11-progress-v1',
        'status': status,
        'host': socket.gethostname(),
        'pid': os.getpid(),
        'workers': workers,
        'started_utc': started_utc,
        'updated_utc': utc_now(),
        'elapsed_seconds': round(time.time() - started_ts, 2),
        'attribution': ATTRIBUTION_META,
        'parameters': {
            'T': frac_to_str(T_VAL),
            'T_float': float(T_VAL),
            'D': frac_to_str(D_VAL),
            'D_float': float(D_VAL),
            'start_depth': START_DEPTH,
            'max_depth': MAX_DEPTH,
            'certs_dir': str(certs_dir),
        },
        'boundary': {
            'file': 'boundary_482.json',
            'sha256': boundary_sha,
            'passed': bool(boundary_summary and boundary_summary.get('certified')),
            'x_le_one_third_passed': bool(boundary_summary and boundary_summary['x_le_one_third']['passed']),
            'dense_slice_leaves': boundary_summary['dense_branch']['dense_slice_leaves'] if boundary_summary else None,
            'dense_total_leaves': boundary_summary['dense_branch']['dense_total_leaves_including_x_le_1_3'] if boundary_summary else None,
        },
        'progress': {
            'assigned_total': len(assigned_slices),
            'assigned_completed': len(assigned_done),
            'assigned_remaining_count': len(assigned_remaining),
            'assigned_remaining': assigned_remaining,
            'global_completed_in_certs_dir': len(all_present),
            'global_total': 64,
            'failed_count': len(failed_slices),
            'failed': {str(k): v for k, v in sorted(failed_slices.items())},
        },
        'summary_totals': {
            'elem_leaves': total_elem_leaves,
            'sdp_leaves': total_sdp_leaves,
            'exact_certs': total_exact_certs,
            'worst_max_lhs_Q': frac_to_str(max(worst_list)) if worst_list else None,
            'worst_max_lhs_float': float(max(worst_list)) if worst_list else None,
            'min_D_diag_Q': frac_to_str(min(min_d_list)) if min_d_list else None,
            'min_D_diag_float': float(min(min_d_list)) if min_d_list else None,
        },
        'slices': {f'{i:02d}': all_present[i] for i in sorted(all_present.keys())},
    }
    atomic_write_json(manifest_path, manifest)


def main():
    parser = argparse.ArgumentParser(description='Erdős #128 R11 Eriksson-Fusion Exact 64-Slice Runner (T=241/10000)')
    parser.add_argument('--workers', type=int, default=6, help='Single-threaded worker processes (default: 6)')
    parser.add_argument('--slices', type=str, default='all', help='Slice range/list, e.g. "20-45" or "0-19,46-63" or "all"')
    parser.add_argument('--certs-dir', type=str, default=str(HERE / 'certs_482'), help='Checkpoint directory')
    parser.add_argument('--manifest', type=str, default=str(HERE / 'progress_482.json'), help='Atomic JSON progress manifest path')
    parser.add_argument('--skip-boundary', action='store_true', help='Skip re-running boundary_482.json if already present')
    parser.add_argument('--no-canary-first', action='store_true', help='Pure hardest-first without placing 1 lightest SDP canary first')
    parser.add_argument('--reverify', type=str, default='', help='Re-verify a saved slice_XX.json.gz file from scratch and exit')
    args = parser.parse_args()

    if args.reverify:
        reverify_slice_file(Path(args.reverify))
        return

    certs_dir = Path(args.certs_dir)
    certs_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = Path(args.manifest)
    assigned_slices = parse_slice_spec(args.slices)
    started_utc = utc_now()
    started_ts = time.time()

    print('=' * 88, flush=True)
    print(f'ERDŐS #128 ROUND 11 EXACT ZERO-FLOAT CERTIFICATION AT T = 482/20000 = 241/10000 = 0.024100', flush=True)
    print(f'D = 3701/10000 | start_depth = {START_DEPTH} | max_depth = {MAX_DEPTH} | host = {socket.gethostname()} | pid = {os.getpid()} | workers = {args.workers}', flush=True)
    print(f'Attribution: Lluis Eriksson (ARR-2026-29E9M584AC9CT82C, MIT, https://github.com/lluiseriksson/erdos128-matching-intersection)', flush=True)
    print(f'Assigned slices ({len(assigned_slices)}): {args.slices} | certs_dir = {certs_dir}', flush=True)
    print('=' * 88, flush=True)

    # 1. Boundary certification (x <= 1/3 + Dense branch m >= M, 159 slice leaves)
    boundary_path = certs_dir / 'boundary_482.json'
    if args.skip_boundary and boundary_path.exists():
        boundary_summary = json.loads(boundary_path.read_text(encoding='utf-8'))
        boundary_sha = sha256_file(boundary_path)
        print(f'[BOUNDARY REUSED] {boundary_path} | sha256={boundary_sha[:16]}...', flush=True)
    else:
        boundary_summary, boundary_sha = certify_boundary(certs_dir)
        b_x = boundary_summary['x_le_one_third']
        b_d = boundary_summary['dense_branch']
        print(
            f'[BOUNDARY CERTIFIED] F(D)={boundary_summary["bcl_degree_cap"]["F_D"]} < T | '
            f'x<=1/3: {b_x["lhs"]} > {b_x["rhs_I"]} (PASS) | '
            f'Dense(m>=M): {b_d["dense_slice_leaves"]} slice leaves ({b_d["dense_total_leaves_including_x_le_1_3"]} total, 0 survivors) | '
            f'sha256={boundary_sha[:16]}... ({boundary_summary["total_wall_seconds"]:.2f}s)',
            flush=True,
        )

    # 2. Scan existing checkpoints in certs_dir for resumability
    slice_records: dict[int, dict] = {}
    failed_slices: dict[int, str] = {}
    pending_slices: list[int] = []
    for s_i in assigned_slices:
        p = certs_dir / f'slice_{s_i:02d}.json.gz'
        chk = inspect_existing_checkpoint(p, s_i)
        if chk is not None:
            slice_records[s_i] = chk
        else:
            pending_slices.append(s_i)

    if slice_records:
        print(f'[RESUME] Loaded {len(slice_records)} already-certified slices from {certs_dir}: {sorted(slice_records.keys())}', flush=True)

    # Order pending slices:
    #   (a) Purely elementary slices first (<0.1s total, zero SDP compute)
    #   (b) SDP slices hardest-first (optionally with 1 lightest SDP canary first to verify SDP checkpoint pipeline within ~30s)
    pending_elem = [s for s in pending_slices if s in KNOWN_ELEM_SLICES]
    pending_sdp = sorted([s for s in pending_slices if s not in KNOWN_ELEM_SLICES], key=lambda s: HARDEST_RANK[s])
    if pending_sdp and not args.no_canary_first and len(pending_sdp) >= 2:
        canary = pending_sdp.pop()  # lightest SDP slice in this shard
        pending_sdp.insert(0, canary)

    queue = pending_elem + pending_sdp
    print(f'[QUEUE] {len(pending_elem)} elementary + {len(pending_sdp)} SDP slices queued: {queue}', flush=True)

    write_manifest(
        manifest_path, certs_dir, assigned_slices, args.workers,
        boundary_summary, boundary_sha, slice_records, failed_slices,
        started_utc, started_ts, status='running',
    )

    # 3. Execute queue with bounded ProcessPoolExecutor (1-thread workers)
    if queue:
        # Run quick elementary slices inline first (<0.1s) so manifest reflects them immediately
        for s_i in pending_elem:
            rec = certify_slice_worker((s_i, str(certs_dir)))
            slice_records[s_i] = rec
            print(
                f'  [CERTIFIED ELEM] slice {s_i:02d} | elem={rec["elem_leaves"]:3d} | '
                f'bytes={rec["bytes"]:4d} sha256={rec["sha256"][:12]}... ({rec["wall_seconds"]:.2f}s)',
                flush=True,
            )
        if pending_elem:
            write_manifest(
                manifest_path, certs_dir, assigned_slices, args.workers,
                boundary_summary, boundary_sha, slice_records, failed_slices,
                started_utc, started_ts, status='running',
            )

        if pending_sdp:
            with ProcessPoolExecutor(max_workers=args.workers) as ex:
                futs = {
                    ex.submit(certify_slice_worker, (s_i, str(certs_dir))): s_i
                    for s_i in pending_sdp
                }
                for fut in as_completed(futs):
                    s_i = futs[fut]
                    try:
                        rec = fut.result()
                        slice_records[s_i] = rec
                        d_str = (
                            f'min={rec["sdp_depth_min"]} max={rec["sdp_depth_max"]}'
                            if rec['sdp_depth_min'] is not None else 'none'
                        )
                        wl_str = f'{rec["worst_max_lhs_float"]:+.3e}' if rec['worst_max_lhs_float'] is not None else 'n/a'
                        print(
                            f'  [CERTIFIED SDP]  slice {s_i:02d} | elem={rec["elem_leaves"]:3d} '
                            f'sdp_leaves={rec["sdp_leaf_count"]:2d} certs={rec["exact_cert_count"]:3d} | '
                            f'depth({d_str}) tree_max={rec["tree_max_depth"]:2d} | worst={wl_str} | '
                            f'{rec["bytes"]/1024:.1f}KB sha256={rec["sha256"][:12]}... ({rec["wall_seconds"]:.1f}s)',
                            flush=True,
                        )
                    except Exception as exc:
                        failed_slices[s_i] = repr(exc)
                        print(f'  [FAILED]         slice {s_i:02d}: {exc}', flush=True)
                    write_manifest(
                        manifest_path, certs_dir, assigned_slices, args.workers,
                        boundary_summary, boundary_sha, slice_records, failed_slices,
                        started_utc, started_ts, status='running',
                    )

    final_status = 'completed' if not failed_slices else 'completed_with_failures'
    write_manifest(
        manifest_path, certs_dir, assigned_slices, args.workers,
        boundary_summary, boundary_sha, slice_records, failed_slices,
        started_utc, started_ts, status=final_status,
    )
    print('=' * 88, flush=True)
    print(
        f'=== WAVE FINISHED ({final_status}) | {len(slice_records)}/{len(assigned_slices)} assigned slices certified '
        f'| failed={len(failed_slices)} | wall={time.time()-started_ts:.1f}s ===',
        flush=True,
    )
    print('=' * 88, flush=True)


if __name__ == '__main__':
    main()
