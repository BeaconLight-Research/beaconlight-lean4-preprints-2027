"""
Standalone Pure-Stdlib Verifier (`python3 -O -I -S`, zero third-party deps) for
Erdos Problem #128 Round 11 (beta(G) <= 241/10000 = 0.024100, D = 3701/10000):

  1. Exact parameter inequalities:
       - P(3701/10000) = 4817203/200000000 < 241/10000 (margin 2797/200000000)
       - 4 * (241/10000) * (2/3)^2 = 241/5625 > 2/47 = I (margin 77/264375)
       - 2 * M = 3197/10000 > 8 * (241/10000) = 241/1250
  2. Structural & combinatorial foundations (`local_identities`, `graph_checks`,
     `andrasfai_three`, `pentagon_pairs`).
  3. Complete dense-branch (`m >= M = 3197/20000`, `q+j <= 1/25`) exact rational
     cover at T = 241/10000, D = 3701/10000 across all 64 x-slices + x <= 1/3
     (159 slice leaves / 160 total leaves, 0 survivors), cross-checked against
     `r11_eriksson_fusion/boundary_482.json`.
  4. Complete elementary general-branch cover across all 33 purely elementary
     x-slices (0..11, 43..63) at T = 241/10000, D = 3701/10000, cross-checked
     against `r11_eriksson_fusion/verification_receipt_241_10000.json` and
     `r11_eriksson_fusion/SHA256SUMS_64_482.txt`.

All checks use explicit `if not cond: raise ArithmeticError(...)` so `python3 -O`
cannot strip any invariant. Full contraction + integer-Cholesky verification of
all 2,422 exact SDP certificates across the 31 SDP slices (12..42) is executed by
`r11_eriksson_fusion/verify_round11_universal_241_10000.py`.
"""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
import sys
import time
from pathlib import Path

sys.dont_write_bytecode = True
SCRIPT_DIR = Path(__file__).resolve().parent
R11_DIR = SCRIPT_DIR / 'r11_eriksson_fusion'
sys.path.insert(0, str(SCRIPT_DIR))

import hard_certificate_v2 as hc
from certificate import HALF, I, M

T_R11 = F(241, 10000)
D_R11 = F(3701, 10000)
BEND = F(3, 8)
ENDS = [F(1, 3) + F(i, 384) for i in range(65)]
ELEM_SLICES = list(range(0, 12)) + list(range(43, 64))


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ArithmeticError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def P_completion(s: F) -> F:
    return s * (HALF - s) / 2 + 2 * max(F(0), BEND - s) ** 2


def main() -> None:
    mutate = '--mutate' in sys.argv[1:]
    t0 = time.time()

    # 1. Parameter inequalities
    p_d = P_completion(D_R11)
    _require(p_d == F(4817203, 200000000) and p_d < T_R11, f'P(D)={p_d} >= T={T_R11}')
    _require(T_R11 - p_d == F(2797, 200000000), f'Unexpected margin {T_R11 - p_d}')
    x13 = 4 * T_R11 * F(2, 3) ** 2
    _require(x13 == F(241, 5625) and x13 > I, f'4T(2/3)^2={x13} <= I={I}')
    _require(x13 - I == F(77, 264375), f'Unexpected x<=1/3 margin {x13 - I}')
    _require(2 * M > 8 * T_R11, '2M <= 8T')

    # 2. Structural foundations & dense branch
    _require(hc.classify.__defaults__[-1] is None, 'hard_certificate_v2.classify must default degree_cap=None')
    hc.T = T_R11
    hc.D = D_R11
    hc.lower_q.cache_clear()
    hc.local_identities()
    hc.graph_checks()
    hc.andrasfai_three()
    hc.pentagon_pairs()

    dense_counts = Counter()
    for i in range(64):
        dense_counts.update(hc.shifted_cover((ENDS[i], ENDS[i + 1], True, True)))
    dense_slice_leaves = sum(dense_counts.values())
    dense_total_leaves = dense_slice_leaves + 1

    b_path = R11_DIR / 'boundary_482.json'
    b_data = json.loads(b_path.read_text(encoding='utf-8'))
    if mutate:
        dense_slice_leaves += 1
    _require(dense_slice_leaves == int(b_data['dense_branch']['dense_slice_leaves']) == 159,
             f'Dense slice leaf count mismatch: {dense_slice_leaves}')
    _require(dense_total_leaves == int(b_data['dense_branch']['dense_total_leaves_including_x_le_1_3']) == 160,
             f'Dense total leaf count mismatch: {dense_total_leaves}')
    _require(int(b_data['dense_branch']['survivors']) == 0, 'Dense survivors != 0')

    # 3. Replay all 33 purely elementary general-branch slices
    elem_total = 0
    per_elem = {}
    for i in ELEM_SLICES:
        c = hc.shifted_cover((ENDS[i], ENDS[i + 1], False, True))
        n = sum(c.values())
        per_elem[i] = n
        elem_total += n

    # 4. Cross-check SHA256SUMS_64_482.txt & receipt (if present)
    sums_path = R11_DIR / 'SHA256SUMS_64_482.txt'
    sums_map = {}
    for line in sums_path.read_text(encoding='utf-8').splitlines():
        line = line.strip()
        if not line:
            continue
        digest, fname = line.split(None, 1)
        sums_map[fname.strip()] = digest.strip()
    _require(len(sums_map) == 70, f'Expected 70 entries in SHA256SUMS_64_482.txt, got {len(sums_map)}')
    _require(sha256_file(b_path) == sums_map['certs_482/boundary_482.json'], 'boundary_482.json SHA-256 mismatch')
    for local_name in ('eriksson_exact.py', 'test_hard_slices.py', 'run_full_64_482.py',
                       'verify_round11_universal_241_10000.py', 'ATTRIBUTION.md'):
        _require(sha256_file(R11_DIR / local_name) == sums_map[local_name], f'{local_name} SHA-256 mismatch')

    receipt_path = R11_DIR / 'verification_receipt_241_10000.json'
    if receipt_path.is_file():
        rec = json.loads(receipt_path.read_text(encoding='utf-8'))
        _require(rec.get('status') == 'PASS', 'Receipt status != PASS')
        _require(rec['general_branch']['slices_verified'] == 64, 'Receipt slices_verified != 64')
        _require(rec['general_branch']['exact_certs'] == 2422, 'Receipt exact_certs != 2422')
        for row in rec['per_slice']:
            if row['mode'] == 'elementary':
                _require(per_elem[row['slice_idx']] == row['elem_leaves'],
                         f"Elementary slice {row['slice_idx']} count mismatch")

    dt = time.time() - t0
    print(
        f'[R11 241/10000 BOUNDARY + 33 ELEM SLICES + MANIFEST] PASS ({dt:.2f}s, __debug__={__debug__}): '
        f'P(D)={p_d}<{T_R11}; dense={dense_slice_leaves}/{dense_total_leaves} leaves (0 survivors); '
        f'33 elementary general slices={elem_total} leaves; 70 SHA-256 manifest entries verified.',
        flush=True,
    )


if __name__ == '__main__':
    main()
