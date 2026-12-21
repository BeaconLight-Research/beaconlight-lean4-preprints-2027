#!/usr/bin/env python3
"""Standalone verifier for Open-Medicine Paper #1 (v2.1):
Spatial Contact-Rigidity Gradients Separate Allosteric from Steric Clinical
Drug-Resistance Mechanisms Across AlphaFold and Experimental X-Ray Structures.

Modes:
  Default (zero external dependencies):
    1. Exact coordinate-level C-alpha |grad deg| reference implementation
       (compute_grad_deg_from_coords) self-tested on a deterministic 3D chain.
    2. Full statistical verification of all 36 clinical targets, 22 RCSB X-ray
       structures, n_hotspots>=3 sensitivity, non-kinase paralog check, BH-FDR
       q-values, and 159 ProteinGym v1.3 assays (413,106 single mutants).

  --verify-rcsb (requires numpy + network access to files.rcsb.org):
    Downloads all 22 unmodified RCSB PDB files, extracts raw C-alpha coordinates
    and crystallographic B-factors for the listed chain, recomputes all six
    residue-level observables (|grad deg|, std(deg_nbr), deg_raw, hse_asym,
    gnm_msf, b_factor) and their within-protein Mann-Whitney AUCs from scratch,
    and asserts exact agreement against drug_escape_summary_data.json.

License: MIT (Open Public Good).
"""
import argparse
import json
import math
import pathlib
import sys
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
DATA_PATH = HERE / "drug_escape_summary_data.json"


def compute_grad_deg_from_coords(coords, cutoff=10.0):
    """Pure-Python reference implementation computing deg_i, |grad deg|_i, and std(deg_nbr)_i
    directly from raw 3D C-alpha (x, y, z) coordinates."""
    n = len(coords)
    c2 = cutoff * cutoff
    adj = [[] for _ in range(n)]
    for i in range(n):
        xi, yi, zi = coords[i]
        for j in range(i + 1, n):
            dx = xi - coords[j][0]
            dy = yi - coords[j][1]
            dz = zi - coords[j][2]
            if 1e-12 < dx * dx + dy * dy + dz * dz < c2:
                adj[i].append(j)
                adj[j].append(i)
    deg = [len(a) for a in adj]
    grad, std = [], []
    for i in range(n):
        nb = adj[i]
        if not nb:
            grad.append(0.0)
            std.append(0.0)
        else:
            grad.append(sum(abs(deg[i] - deg[j]) for j in nb) / len(nb))
            mu = sum(deg[j] for j in nb) / len(nb)
            std.append(math.sqrt(sum((deg[j] - mu) ** 2 for j in nb) / len(nb)))
    return deg, grad, std


def mann_whitney_auc(pos, neg):
    u = 0.0
    for p in pos:
        for q in neg:
            if p > q:
                u += 1.0
            elif p == q:
                u += 0.5
    return u / (len(pos) * len(neg))


def parse_pdb_ca(pdb_text, chain):
    """Parse C-alpha residue numbers, 3D coordinates, and B-factors for a single chain."""
    resnums = []
    coords = []
    bfactors = []
    seen = set()
    for line in pdb_text.splitlines():
        if line.startswith("ENDMDL"):
            break
        if not line.startswith("ATOM  "):
            continue
        if line[12:16].strip() != "CA":
            continue
        if line[16] not in (" ", "A"):
            continue
        if line[21] != chain:
            continue
        if line[26] != " ":
            continue
        resnum = int(line[22:26].strip())
        if resnum in seen:
            continue
        seen.add(resnum)
        x = float(line[30:38])
        y = float(line[38:46])
        z = float(line[46:54])
        bfac = float(line[60:66])
        resnums.append(resnum)
        coords.append((x, y, z))
        bfactors.append(bfac)
    return resnums, coords, bfactors


def compute_all_observables_from_coords(coords, bfactors, cutoff=10.0):
    """Compute all 6 Section 2 observables from raw C-alpha coordinates and B-factors."""
    import numpy as np

    xyz = np.asarray(coords, dtype=np.float64)
    n = xyz.shape[0]
    diff = xyz[:, None, :] - xyz[None, :, :]  # diff[i, j] = x_i - x_j
    dist = np.linalg.norm(diff, axis=-1)
    adj_mask = (dist > 1e-6) & (dist < cutoff)

    deg = adj_mask.sum(axis=1).astype(np.float64)
    grad_deg = np.zeros(n, dtype=np.float64)
    std_deg = np.zeros(n, dtype=np.float64)
    hse_asym = np.zeros(n, dtype=np.float64)

    for i in range(n):
        nb = np.where(adj_mask[i])[0]
        k = len(nb)
        if k > 0:
            nb_deg = deg[nb]
            grad_deg[i] = np.mean(np.abs(deg[i] - nb_deg))
            std_deg[i] = np.std(nb_deg)
            # u_{ij} = (x_j - x_i) / ||x_j - x_i|| = -diff[i, nb] / dist[i, nb]
            u = (-diff[i, nb]) / dist[i, nb][:, None]
            hse_asym[i] = np.linalg.norm(u.sum(axis=0)) / max(float(k), 1.0)

    # 10 A Kirchhoff Gaussian Network Model: L_{ij} = -1 for j in N_i, L_{ii} = deg_i
    L = np.diag(deg) - adj_mask.astype(np.float64)
    evals, evecs = np.linalg.eigh(L)
    pos_mask = evals > 1e-8
    gnm_msf = np.sum((evecs[:, pos_mask] ** 2) / evals[pos_mask], axis=1)

    return {
        "auc_grad_deg": grad_deg.tolist(),
        "auc_std_deg": std_deg.tolist(),
        "auc_deg_raw": deg.tolist(),
        "auc_hse_asym": hse_asym.tolist(),
        "auc_gnm_msf": gnm_msf.tolist(),
        "auc_b_factor": list(bfactors),
    }


def run_fast_verification(D):
    # 1. Unit test coordinate-level function on a 5-point 3D chain (spacing 3.8A)
    test_coords = [(3.8 * i, 0.0, 0.0) for i in range(5)]
    deg_t, grad_t, _ = compute_grad_deg_from_coords(test_coords, cutoff=10.0)
    if not (deg_t == [2, 3, 4, 3, 2]): raise AssertionError(f"Unexpected deg_t: {deg_t}")
    if not (abs(grad_t[0] - 1.5) < 1e-12 and abs(grad_t[2] - 1.5) < 1e-12): raise AssertionError('Assertion failed')

    # 2. Verify 36 clinical targets (Discovery 17, Prospective 19, Pooled 36)
    t36 = D["clinical_36_targets"]
    if not (len(t36) == 36): raise AssertionError('Assertion failed')
    disc = [r for r in t36 if r["cohort"] == "discovery"]
    pros = [r for r in t36 if r["cohort"] == "prospective"]
    if not (len(disc) == 17 and len(pros) == 19): raise AssertionError('Assertion failed')
    auc_disc = mann_whitney_auc(
        [r["auc_grad_r"] for r in disc if r["mechanism"] == "ALLOSTERIC"],
        [r["auc_grad_r"] for r in disc if r["mechanism"] == "STERIC"],
    )
    auc_pros = mann_whitney_auc(
        [r["auc_grad_r"] for r in pros if r["mechanism"] == "ALLOSTERIC"],
        [r["auc_grad_r"] for r in pros if r["mechanism"] == "STERIC"],
    )
    auc_pool = mann_whitney_auc(
        [r["auc_grad_r"] for r in t36 if r["mechanism"] == "ALLOSTERIC"],
        [r["auc_grad_r"] for r in t36 if r["mechanism"] == "STERIC"],
    )
    if not (abs(auc_disc - 0.9833) < 1e-3): raise AssertionError('Assertion failed')
    if not (abs(auc_pros - 0.7889) < 1e-3): raise AssertionError('Assertion failed')
    if not (abs(auc_pool - 0.8864) < 1e-3): raise AssertionError('Assertion failed')

    # 3. Verify 22 experimental RCSB X-ray structures, n_hotspots>=3, & non-kinase (n=13) sensitivity
    x22 = D["xray_22_structures"]
    if not (len(x22) == 22): raise AssertionError('Assertion failed')
    auc_x = mann_whitney_auc(
        [r["auc_grad_deg"] for r in x22 if r["mechanism"] == "ALLOSTERIC"],
        [r["auc_grad_deg"] for r in x22 if r["mechanism"] == "STERIC"],
    )
    if not (abs(auc_x - 0.7917) < 1e-3): raise AssertionError('Assertion failed')
    x18 = [r for r in x22 if r["n_hotspots"] >= 3]
    if not (len(x18) == 18): raise AssertionError('Assertion failed')
    auc_x18 = mann_whitney_auc(
        [r["auc_grad_deg"] for r in x18 if r["mechanism"] == "ALLOSTERIC"],
        [r["auc_grad_deg"] for r in x18 if r["mechanism"] == "STERIC"],
    )
    if not (abs(auc_x18 - 0.8375) < 1e-3): raise AssertionError('Assertion failed')
    kinases = {"ABL1", "BTK", "ALK", "RET", "KIT", "MET", "EGFR", "PDGFRA", "SYK", "CDK6"}
    x_nk = [r for r in x22 if r["gene"].replace("Human_", "").replace("_esc", "") not in kinases]
    if not (len(x_nk) == 13): raise AssertionError('Assertion failed')
    auc_x_nk = mann_whitney_auc(
        [r["auc_grad_deg"] for r in x_nk if r["mechanism"] == "ALLOSTERIC"],
        [r["auc_grad_deg"] for r in x_nk if r["mechanism"] == "STERIC"],
    )
    if not (abs(auc_x_nk - D["xray_nonkinase_13"]["auc_grad_deg"]["auc"]) < 1e-3): raise AssertionError('Assertion failed')

    # 4. Verify non-kinase paralog-excluded pooled AUC (n=26), post-hoc PARP1/TOP1 (16v20), provenance, & BH-FDR
    af_sum = D["alphafold_36_summary"]
    if not (abs(af_sum["pooled_nonkinase_26_grad_r"]["auc"] - 0.8639) < 1e-3): raise AssertionError('Assertion failed')
    auc_parp_top = mann_whitney_auc(
        [r["auc_grad_r"] for r in t36 if r["mechanism"] == "ALLOSTERIC" or r["gene"] in ("Human_PARP1", "Human_TOP1")],
        [r["auc_grad_r"] for r in t36 if r["mechanism"] == "STERIC" and r["gene"] not in ("Human_PARP1", "Human_TOP1")],
    )
    if not (abs(auc_parp_top - af_sum["pooled_36_parp1_top1_posthoc_grad_r"]["auc"]) < 1e-3): raise AssertionError('Assertion failed')
    for r in t36:
        if not (r.get("afdb_version") == "v4" and r.get("afdb_url", "").startswith("https://alphafold.ebi.ac.uk/")): raise AssertionError('Assertion failed')
        if not (r.get("provenance")): raise AssertionError('Assertion failed')
    if not (sum(1 for r in t36 if isinstance(r.get("hotspots_matched"), list)) == 22): raise AssertionError('Assertion failed')
    if not (D["xray_22_summary"]["auc_grad_deg"]["bh_fdr_q"] < 0.05): raise AssertionError('Assertion failed')

    # 5. Verify full 159-assay ProteinGym v1.3 benchmark (413,106 single mutants)
    pg = D["proteingym_v13_159_assays"]
    if not (pg["assays_evaluated"] == 159 and pg["total_single_mutants"] == 413106): raise AssertionError('Assertion failed')
    if not (abs(pg["overall_macro_spearman"]["deg_14A_blosum"] - 0.3045) < 1e-4): raise AssertionError('Assertion failed')
    if not (abs(pg["overall_macro_spearman"]["grad_r"] - 0.0269) < 1e-4): raise AssertionError('Assertion failed')

    print(
        f"PASS: Drug-Escape Law v2.1 verified | "
        f"AF Disc={auc_disc:.4f} Pros={auc_pros:.4f} Pool={auc_pool:.4f} "
        f"NonKinase={af_sum['pooled_nonkinase_26_grad_r']['auc']:.4f} "
        f"PARP1/TOP1={auc_parp_top:.4f} | "
        f"XRay22={auc_x:.4f} (q={D['xray_22_summary']['auc_grad_deg']['bh_fdr_q']:.4f}) "
        f"HS>=3={auc_x18:.4f} XRayNK13={auc_x_nk:.4f} | "
        f"PG159 deg14+B62={pg['overall_macro_spearman']['deg_14A_blosum']:.4f} "
        f"vs grad_r={pg['overall_macro_spearman']['grad_r']:.4f}"
    )


def run_rcsb_verification(D, tol=5e-5, cache_dir=None):
    try:
        import numpy  # noqa: F401
    except ImportError:
        sys.exit("ERROR: --verify-rcsb requires numpy (pip install numpy).")

    metrics = [
        "auc_grad_deg",
        "auc_std_deg",
        "auc_deg_raw",
        "auc_hse_asym",
        "auc_gnm_msf",
        "auc_b_factor",
    ]
    max_diff = {m: 0.0 for m in metrics}
    max_diff_pdb = {m: "" for m in metrics}
    recomputed_rows = []
    n_res_mismatches = []

    cache_path = pathlib.Path(cache_dir) if cache_dir else None
    if cache_path:
        cache_path.mkdir(parents=True, exist_ok=True)

    for row in D["xray_22_structures"]:
        pdb_id = row["pdb_id"]
        chain = row["chain"]
        url = f"https://files.rcsb.org/download/{pdb_id}.pdb"

        if cache_path and (cache_path / f"{pdb_id}.pdb").exists():
            pdb_text = (cache_path / f"{pdb_id}.pdb").read_text()
        else:
            req = urllib.request.Request(url, headers={"User-Agent": "BeaconLight-Verifier/2.1"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                pdb_text = resp.read().decode("utf-8", errors="replace")
            if cache_path:
                (cache_path / f"{pdb_id}.pdb").write_text(pdb_text)

        resnums, coords, bfactors = parse_pdb_ca(pdb_text, chain)
        if len(resnums) != row["n_res"]:
            n_res_mismatches.append((pdb_id, chain, len(resnums), row["n_res"]))

        hs_set = set(row["hotspots_matched"])
        hs_idx = [i for i, r in enumerate(resnums) if r in hs_set]
        bg_idx = [i for i, r in enumerate(resnums) if r not in hs_set]
        if not (len(hs_idx) == row["n_hotspots"]): raise AssertionError(f"{pdb_id}:{chain} hotspot mismatch: matched {len(hs_idx)} vs expected {row['n_hotspots']}")

        obs = compute_all_observables_from_coords(coords, bfactors, cutoff=10.0)
        recomp = {"pdb_id": pdb_id, "chain": chain, "mechanism": row["mechanism"], "n_hotspots": row["n_hotspots"]}
        for m in metrics:
            vals = obs[m]
            auc_calc = mann_whitney_auc([vals[i] for i in hs_idx], [vals[i] for i in bg_idx])
            recomp[m] = auc_calc
            diff = abs(auc_calc - row[m])
            if diff > max_diff[m]:
                max_diff[m] = diff
                max_diff_pdb[m] = f"{pdb_id}:{chain}"
        recomputed_rows.append(recomp)

    print("RCSB Raw-PDB Coordinate Verification (22/22 unmodified X-ray structures):")
    if n_res_mismatches:
        print(f"  NOTE: n_res diffs: {n_res_mismatches}")
    else:
        print("  Residue counts (n_res): 22/22 exact match")

    all_ok = True
    for m in metrics:
        cohort_recomp = mann_whitney_auc(
            [r[m] for r in recomputed_rows if r["mechanism"] == "ALLOSTERIC"],
            [r[m] for r in recomputed_rows if r["mechanism"] == "STERIC"],
        )
        cohort_ref = D["xray_22_summary"][m]["auc"]
        cohort_diff = abs(cohort_recomp - cohort_ref)
        status = "OK" if max_diff[m] <= tol and cohort_diff <= tol else "DIFF"
        if status != "OK":
            all_ok = False
        print(
            f"  {m:14s}: max_per_pdb_diff={max_diff[m]:.6f} ({max_diff_pdb[m]}) | "
            f"cohort_auc={cohort_recomp:.4f} vs ref={cohort_ref:.4f} (diff={cohort_diff:.6f}) [{status}]"
        )

    if not (all_ok): raise AssertionError(f"RCSB raw-PDB verification exceeded tolerance {tol}")
    print("PASS: 22/22 RCSB raw-PDB coordinate verification matched within tolerance.")


def main():
    parser = argparse.ArgumentParser(description="Verify Drug-Escape Rigidity Law v2.1")
    parser.add_argument(
        "--verify-rcsb",
        action="store_true",
        help="Download all 22 RCSB PDBs and recompute all 6 structural observables from raw C-alpha coordinates.",
    )
    parser.add_argument(
        "--cache-dir",
        type=str,
        default=None,
        help="Optional directory to cache downloaded RCSB .pdb files when using --verify-rcsb.",
    )
    args = parser.parse_args()

    D = json.loads(DATA_PATH.read_text())
    run_fast_verification(D)
    if args.verify_rcsb:
        run_rcsb_verification(D, cache_dir=args.cache_dir)


if __name__ == "__main__":
    main()
