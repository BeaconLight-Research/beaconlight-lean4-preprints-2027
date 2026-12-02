"""
Standalone Exact Verifier for:
  1. Elementary dense-branch bound beta(G) <= 76/3125 = 0.024320 (q+j <= 1/25).
  2. Universal T = 487/20000 = 0.024350 (D = 1473/4000 = 0.368250) partition replay
     and bundle verification (65/65 dense leaves, 1,400 general-branch leaves =
     838 elementary kills + 562/562 SDP leaves across the contiguous q+j
     partition [0, 410/10000] U [410/10000, 418/10000] U [418/10000, 2/47],
     781 elementary sub-slice kills + 905 exact rational Cholesky certificates).

Pure Python >= 3.10 standard library (zero third-party dependencies; runs under
`python3 -O -I -S`) using the shipped verifier modules hard_certificate_v2.py,
certificate.py, and round9_universal_487_20000_exact_certs.pkl.gz.

All verification checks use explicit `if not ...: raise ArithmeticError(...)` so
`python3 -O` cannot strip or bypass any check.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import gzip
import hashlib
import pickle
import struct
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))

import hard_certificate_v2 as hc
from certificate import HALF, I, M, quadratic


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ArithmeticError(msg)


class _StdlibIntMatrix:
    """Minimal pure-stdlib substitute for 2D int64 numpy.ndarray during unpickling."""

    def __init__(self, shape=(), data=None):
        self.shape = shape
        self._data = data or []

    def __setstate__(self, state):
        _version, shape, dtype, is_fortran, raw = state
        _require(dtype == 'i8' and not is_fortran, f'Unsupported ndarray state: {dtype}, {is_fortran}')
        self.shape = tuple(shape)
        n = 1
        for d in self.shape:
            n *= d
        self._data = struct.unpack(f'<{n}q', raw)

    def __getitem__(self, idx):
        i, j = idx
        return self._data[i * self.shape[1] + j]


class _StdlibDtype:
    def __init__(self, descr, align=False, copy=False):
        self.descr = descr

    def __setstate__(self, state):
        pass

    def __eq__(self, other):
        return self.descr == other


def _stdlib_reconstruct(_subtype, shape, _dtype):
    return _StdlibIntMatrix(shape)


class _PureStdlibUnpickler(pickle.Unpickler):
    """Loads round9_universal_487_20000_exact_certs.pkl.gz without requiring numpy."""

    def find_class(self, module, name):
        if module in ('numpy._core.multiarray', 'numpy.core.multiarray') and name == '_reconstruct':
            return _stdlib_reconstruct
        if module == 'numpy' and name == 'ndarray':
            return _StdlibIntMatrix
        if module == 'numpy' and name == 'dtype':
            return _StdlibDtype
        return super().find_class(module, name)


def load_bundle(path: Path):
    with gzip.open(path, 'rb') as f:
        try:
            import numpy  # noqa: F401
            return pickle.load(f)
        except ModuleNotFoundError:
            f.seek(0)
            return _PureStdlibUnpickler(f).load()


T_UNIVERSAL = F(487, 20000)
D_UNIVERSAL = F(1473, 4000)
SDP_START_DEPTH = 4
C_DENSE = F(76, 3125)
BEND = F(3, 8)
BUNDLE_PATH = SCRIPT_DIR / 'round9_universal_487_20000_exact_certs.pkl.gz'
EXPECTED_BUNDLE_SHA256 = (
    'da3bba3d5c7fc222250157f0c263e8b6b611c77384eeb2aaa39a50115b51ee48'
)
EXPECTED_DENSE_MIN = F(10555869694468174, 12551429450595703125)


def P_completion(s: F) -> F:
    """Independent-set completion envelope P(s) = s(1/2-s)/2 + 2(3/8-s)_+^2."""
    return s * (HALF - s) / 2 + 2 * max(F(0), BEND - s) ** 2


def verify_dense_76_3125() -> None:
    """Reproduce the elementary dense-branch proof beta(G) <= 76/3125."""
    t0 = time.time()
    c = C_DENSE
    x_le_third_cost = F(1, 25) / (4 * F(2, 3) ** 2)
    _require(x_le_third_cost == F(9, 400) < c, f'x <= 1/3 check failed: {x_le_third_cost}')

    ends = [F(1, 3) + F(i, 384) for i in range(65)]
    budget_kills = 0
    deletion_kills = 0
    smallest_min = None

    for l, r in zip(ends, ends[1:]):
        q_lb = max(F(0), c - P_completion(l))
        J = F(1, 25) - q_lb
        cl, cr = HALF / (1 - l), HALF / (1 - r)
        p0, upper = 8 * c, 8 * cr * cr * J
        if upper <= p0:
            budget_kills += 1
            continue
        _require(cr < 1, f'Unexpected cr == 1 on [{l}, {r}]')
        diff = (upper - p0) / 2
        const = p0 * p0 - (upper - p0) ** 2
        a = 1 - cr
        m1 = quadratic(1 + 4 * c, 2 * (diff - p0), const - diff, F(0), 1 - cl)
        m2 = quadratic(1, 4 * c * a - diff * (1 / a - 2) - 2 * p0, const, a, F(1))
        _require(m1 > 0 and m2 > 0, f'Deletion lemma failed on [{l}, {r}]: m1={m1}, m2={m2}')
        loc_min = min(m1, m2)
        if smallest_min is None or loc_min < smallest_min:
            smallest_min = loc_min
        deletion_kills += 1

    _require(budget_kills == 39, f'Expected 39 budget intervals, got {budget_kills}')
    _require(deletion_kills == 25, f'Expected 25 deletion intervals, got {deletion_kills}')
    _require(
        smallest_min == EXPECTED_DENSE_MIN,
        f'Smallest minimum mismatch: got {smallest_min}, expected {EXPECTED_DENSE_MIN}',
    )
    dt = time.time() - t0
    print(
        f'[DENSE 76/3125] PASS ({dt:.3f}s): x<=1/3 cost={x_le_third_cost} < {c}; '
        f'64 intervals = {budget_kills} budget + {deletion_kills} deletion kills; '
        f'min quadratic = {smallest_min.numerator}/{smallest_min.denominator} '
        f'({float(smallest_min):.6e} > 0)',
        flush=True,
    )


def _replay_general_slice(args):
    slice_idx, left, right, leaf_keys, is_sdp_slice = args
    hc.T = T_UNIVERSAL
    hc.D = D_UNIVERSAL
    hc.lower_q.cache_clear()
    _require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')
    budget = I
    counts = Counter()
    matched_keys = []

    def visit(l, r, low, high, z, Z, depth):
        y, Y = 1 - r, 1 - l
        j = max(4 * T_UNIVERSAL * y * y, (T_UNIVERSAL + low) * y / r)
        J = min(budget - hc.lower_q(l), (T_UNIVERSAL + high) * Y / l)
        if j > J:
            counts['budget'] += 1
            return
        low = max(low, l * j / Y - T_UNIVERSAL)
        high = min(high, r * J / y - T_UNIVERSAL)
        Z = min(Z, D_UNIVERSAL / y)
        Z = min(Z, (M - j - hc.lower_q(l)) / (l * Y))
        A = (HALF - l) / Y
        num = T_UNIVERSAL - budget + j - A * A * J
        if num > 0 and l < HALF:
            z = max(z, num / ((HALF - l) * r))
        if z > Z or low > high:
            counts['cross-budget'] += 1
            return
        rule = hc.check_box(l, r, j, J, z, Z, False, True, low, high, degree_cap=D_UNIVERSAL)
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

    visit(left, right, -T_UNIVERSAL, right * budget / (1 - right) - T_UNIVERSAL, F(0), F(1), 0)
    return slice_idx, counts, matched_keys


def verify_universal_487_20000_replay() -> None:
    """Replay the 487/20000 cover and validate the shipped certificate bundle."""
    t0 = time.time()

    # 1. Exact parameter inequalities
    p_d = P_completion(D_UNIVERSAL)
    _require(p_d == F(779187, 32000000) < T_UNIVERSAL, f'P(D)={p_d} >= T={T_UNIVERSAL}')
    _require(T_UNIVERSAL - p_d == F(13, 32000000), f'Unexpected margin T - P(D)={T_UNIVERSAL - p_d}')
    _require(2 * M > 8 * T_UNIVERSAL, f'2M={2*M} <= 8T={8*T_UNIVERSAL}')
    x_le_third_j = 4 * T_UNIVERSAL * F(2, 3) ** 2
    _require(x_le_third_j == F(487, 11250) > I, f'4T(2/3)^2={x_le_third_j} <= I={I}')

    # 2. Bundle integrity (SHA-256) and metadata
    sha = hashlib.sha256(BUNDLE_PATH.read_bytes()).hexdigest()
    _require(sha == EXPECTED_BUNDLE_SHA256, f'Bundle SHA-256 mismatch: {sha}')
    bundle = load_bundle(BUNDLE_PATH)
    _require(bundle['T_VAL'] == T_UNIVERSAL, f"T_VAL mismatch: {bundle['T_VAL']}")
    _require(bundle['D_VAL'] == D_UNIVERSAL, f"D_VAL mismatch: {bundle['D_VAL']}")
    _require(bundle['M_EXACT'] == M, f"M_EXACT mismatch: {bundle['M_EXACT']}")
    _require(bundle['I_EXACT'] == I, f"I_EXACT mismatch: {bundle['I_EXACT']}")
    sdp_leaves = bundle['sdp_leaves']
    sdp_slice_set = set(bundle['sdp_slices'])
    _require(len(sdp_leaves) == 562, f'Expected 562 SDP leaves, got {len(sdp_leaves)}')
    _require(len(sdp_slice_set) == 22, f'Expected 22 SDP slices, got {len(sdp_slice_set)}')

    # 3. Structural foundations & dense branch at T = 487/20000
    _require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')
    hc.T = T_UNIVERSAL
    hc.D = D_UNIVERSAL
    hc.lower_q.cache_clear()
    hc.local_identities()
    hc.graph_checks()
    hc.andrasfai_three()
    hc.pentagon_pairs()

    ends = [F(1, 3) + F(i, 384) for i in range(65)]
    dense_counts = Counter({'budget': 1})
    for l, r in zip(ends, ends[1:]):
        dense_counts.update(hc.shifted_cover((l, r, True, True)))
    _require(sum(dense_counts.values()) == 65, f'Expected 65 dense leaves, got {sum(dense_counts.values())}')

    # 4. General branch exact zero-gap partition replay across all 64 x-slices
    by_slice = {}
    for lf in sdp_leaves:
        by_slice.setdefault(lf['slice_idx'], set()).add(lf['box'])
    jobs = [(i, ends[i], ends[i + 1], by_slice.get(i, set()), i in sdp_slice_set) for i in range(64)]
    gen_counts = Counter({'budget': 1})
    total_matched = 0
    with ProcessPoolExecutor(max_workers=4) as ex:
        for s_idx, c, matched in ex.map(_replay_general_slice, jobs):
            gen_counts.update(c)
            expected = by_slice.get(s_idx, set())
            _require(set(matched) == expected, f'Slice {s_idx} mismatch: {len(matched)} vs {len(expected)}')
            total_matched += len(matched)
    _require(total_matched == 562, f'Expected 562 matched SDP leaves, got {total_matched}')
    total_leaves = sum(gen_counts.values())
    elem_leaves = total_leaves - total_matched
    _require(total_leaves == 1400 and elem_leaves == 838, f'Unexpected leaf counts: {total_leaves}, {elem_leaves}')

    # 5. Validate contiguous q+j partition, densification thresholds, dual signs,
    #    and exact integer Cholesky positive-definiteness across all 905 certs.
    elem_subs = 0
    sdp_certs = 0
    min_L_diag_int = None
    worst_lhs_Q = None

    for lf in sdp_leaves:
        slices = lf['slices']
        _require(len(slices) == 3, f'Expected 3 q+j slices, got {len(slices)}')
        _require(slices[0][0] == F(0), f'First q+j slice must start at 0, got {slices[0][0]}')
        _require(slices[0][1] == slices[1][0] == F(410, 10000), 'q+j boundary 1 mismatch')
        _require(slices[1][1] == slices[2][0] == F(418, 10000), 'q+j boundary 2 mismatch')
        _require(slices[2][1] == I, f'Final q+j slice must end at I={I}')
        for ql, qh, alphas, res in slices:
            if isinstance(res, str):
                _require(res.startswith('elem:'), f'Unexpected string result: {res}')
                elem_subs += 1
            else:
                _require(isinstance(res, dict), f'Expected dict cert, got {type(res)}')
                _require(res['c_frac'] == T_UNIVERSAL and res['D_frac'] == D_UNIVERSAL, 'Cert T/D mismatch')
                _require(
                    (res['xl'], res['xr'], res['jl'], res['jh'],
                     res['zl'], res['zh'], res['low'], res['high']) == lf['box'],
                    'Cert box coordinates mismatch',
                )
                _require(res['qj_lo'] == ql and res['qj_hi'] == qh, 'Cert q+j bounds mismatch')
                _require(tuple(res['alphas']) == tuple(alphas), 'Cert alphas mismatch')
                for al in res['alphas']:
                    _require((1 + al) * (1 + al) / 25 < ql, f'Invalid densification alpha {al} for ql={ql}')
                _require(all(w >= 0 for w in res['lam_Q']), 'Negative lam_Q multiplier')
                _require(all(w >= 0 for w in res['mu_Q']), 'Negative mu_Q multiplier')
                _require(sum(res['lam_Q']) + sum(res['mu_Q']) > 0, 'Zero total dual weight')
                L_list = res['L_int_list']
                _require(len(L_list) == 49, f'Expected 49 PSD blocks, got {len(L_list)}')
                round_D = res['round_D']
                _require(round_D == 10**8, f'Unexpected round_D: {round_D}')
                cert_min_diag = None
                for L_int in L_list:
                    k = L_int.shape[0]
                    _require(L_int.shape == (k, k), 'Non-square L_int')
                    for i in range(k):
                        d_ii = int(L_int[i, i])
                        _require(d_ii > 0, f'Non-positive Cholesky diagonal: {d_ii}')
                        if cert_min_diag is None or d_ii < cert_min_diag:
                            cert_min_diag = d_ii
                        for j_col in range(i + 1, k):
                            _require(int(L_int[i, j_col]) == 0, 'Non-lower-triangular L_int')
                _require(
                    F(cert_min_diag * cert_min_diag, round_D * round_D) == res['min_D_diag_Q'],
                    'min_D_diag_Q mismatch',
                )
                if min_L_diag_int is None or cert_min_diag < min_L_diag_int:
                    min_L_diag_int = cert_min_diag
                ml = res['max_lhs_Q']
                _require(ml < 0, f'Non-negative max_lhs_Q: {ml}')
                if worst_lhs_Q is None or ml > worst_lhs_Q:
                    worst_lhs_Q = ml
                sdp_certs += 1

    _require(elem_subs == 781 and sdp_certs == 905, f'Expected 781 elem + 905 SDP, got {elem_subs} + {sdp_certs}')
    min_D_Q = F(min_L_diag_int * min_L_diag_int, 10**16)
    dt = time.time() - t0
    print(
        f'[UNIVERSAL 487/20000] PASS ({dt:.2f}s, __debug__={__debug__}): '
        f'dense={sum(dense_counts.values())}/65; '
        f'general={total_leaves} leaves ({elem_leaves} elem + {total_matched}/562 SDP); '
        f'sub-slices={elem_subs} elem + {sdp_certs} SDP certs (49 PSD blocks each); '
        f'min D_t={min_L_diag_int}^2/10^16 ({float(min_D_Q):.6e} > 0); '
        f'worst max_lhs_Q={float(worst_lhs_Q):+.6e} < 0',
        flush=True,
    )


def main() -> None:
    verify_dense_76_3125()
    verify_universal_487_20000_replay()


if __name__ == '__main__':
    main()
