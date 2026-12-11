"""Replay a dyadic correction with the pinned standalone Arb auditor, offline."""
import argparse
from fractions import Fraction as Fr
import hashlib
import json
from pathlib import Path
import sys

from verify_omitted import PIN

UPSTREAM = PIN / '24-sign-uncertainty-c93'
sys.path.insert(0, str(UPSTREAM / 'audit'))
from audit_verify import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args()
    raw = args.candidate.read_bytes()
    print('Certificate SHA256:', hashlib.sha256(raw).hexdigest(), flush=True)
    cert = json.loads(raw)
    baseline = json.loads((PIN / 'candidate_extended64_0.005.json').read_text())
    assert all(cert[k] == baseline[k] for k in ('base_witness', 'base_witness_sha256', 'base_cutoff_tc', 'zone_end_T0'))
    assert len(cert['g_modes']) == len(baseline['g_modes']) == 64
    assert all((q := Fr(v).denominator).bit_count() == 1 and q <= 2**60 for v in cert['g_modes'])
    assert Fr(cert['claimed_U']) < Fr(baseline['claimed_U'])
    success = verify(str(args.candidate), workers=1, bckpath=str(UPSTREAM / cert['base_witness']))
    print('RESULT:', 'VALID' if success else 'INVALID', flush=True)
    return 0 if success else 1


if __name__ == '__main__':
    sys.exit(main())
