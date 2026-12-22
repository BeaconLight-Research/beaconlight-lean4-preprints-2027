#!/usr/bin/env python3
"""One-command -O-safe portfolio verifier for all 28 BeaconLight archival preprints.

Runs paper_gauntlet.py + shasum -a 256 -c SHA256SUMS.txt across every 2027-* bundle.
Zero third-party deps, zero bare asserts.
"""
import json
import pathlib
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
GAUNTLET = pathlib.Path.home() / ".autonomous" / "scripts" / "paper_gauntlet.py"


def main() -> int:
    bundles = sorted([d for d in REPO_ROOT.iterdir() if d.is_dir() and d.name.startswith("2027-")])
    passed = 0
    failed = 0
    for b in bundles:
        g_proc = subprocess.run([sys.executable, str(GAUNTLET), str(b), "--json"], capture_output=True, text=True)
        g_ok = g_proc.returncode == 0
        g_status = "GAUNTLET_PASS" if g_ok else "GAUNTLET_FAIL"
        sha_file = b / "SHA256SUMS.txt"
        if sha_file.is_file():
            s_proc = subprocess.run(["shasum", "-a", "256", "-c", "SHA256SUMS.txt"], cwd=str(b), capture_output=True, text=True)
            s_ok = s_proc.returncode == 0
        else:
            s_ok = False
        if g_ok and s_ok:
            passed += 1
            print(f"PASS  {b.name:44s} | {g_status} | SHA256SUMS=OK")
        else:
            failed += 1
            err = ""
            if not g_ok:
                try:
                    err += f" gauntlet={json.loads(g_proc.stdout).get('failures')}"
                except Exception:
                    err += f" gauntlet_rc={g_proc.returncode}"
            if not s_ok:
                err += " SHA256SUMS=FAIL"
            print(f"FAIL  {b.name:44s} |{err}")

    print(f"\nPORTFOLIO_SUMMARY: PASS={passed} FAIL={failed} TOTAL={len(bundles)}")
    return 0 if failed == 0 else 2


if __name__ == "__main__":
    sys.exit(main())
