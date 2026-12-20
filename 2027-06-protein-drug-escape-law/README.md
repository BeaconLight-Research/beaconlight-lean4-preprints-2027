# Spatial Contact-Rigidity Gradients Separate Allosteric from Steric Clinical Drug-Resistance Mechanisms (v2.1)

**Author:** Drew Garman (BeaconLight Research)  
**License:** Manuscript CC-BY-4.0; code and data MIT (Open Public Good, zero patent tolls)  
**Companion Page:** https://beaconlightresearch.org/blog/protein-drug-escape-rigidity-law  
**Canonical Repository:** https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027/tree/main/2027-06-protein-drug-escape-law

## Artifacts

- `main.tex` / `main.pdf` — v2.1 manuscript with full 36-target AlphaFold, 22-structure RCSB X-ray, and 159-assay ProteinGym v1.3 tables.
- `verify_drug_escape_law.py` — Standalone verifier supporting both zero-dependency fast verification and live raw-PDB coordinate verification (`--verify-rcsb`).
- `drug_escape_summary_data.json` — Complete machine-readable dataset (36 clinical targets, 22 X-ray structures with matched hotspot residue numbers, and 159 ProteinGym v1.3 assays).

## Reproduction

### 1. Fast Mode (Zero External Dependencies)
Verifies the pure-Python coordinate-level $|\nabla \mathrm{deg}|$ unit test, all 36 AlphaFold clinical targets (discovery $n=17$, prospective $n=19$, pooled $n=36$, non-kinase $n=26$), 22 X-ray structures, $n_{\mathrm{hotspots}} \ge 3$ sensitivity ($n=18$), BH-FDR $q$-values, and all 159 ProteinGym v1.3 assays (413,106 single mutants):

```bash
python3 verify_drug_escape_law.py
```

### 2. Live Raw-PDB Coordinate Verification (`--verify-rcsb`)
Downloads all 22 unmodified RCSB PDB files from `https://files.rcsb.org/download/<PDB>.pdb`, extracts raw C$\alpha$ coordinates and crystallographic $B$-factors for each listed chain, recomputes all six structural observables (`|grad deg|`, `std(deg_nbr)`, `deg_raw`, `hse_asym`, `gnm_msf`, and `b_factor`) from scratch, and asserts exact agreement ($\max |\Delta\mathrm{AUC}| \le 5 \times 10^{-5}$) against `drug_escape_summary_data.json` (requires `numpy` and network access):

```bash
python3 verify_drug_escape_law.py --verify-rcsb
```

Optional local PDB caching:

```bash
python3 verify_drug_escape_law.py --verify-rcsb --cache-dir /tmp/rcsb_cache
```

## SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `verify_drug_escape_law.py` | `d0062e0d96271b1a5024a6701e62efb49f905b538e80c0635d2c5413371eab38` |
| `drug_escape_summary_data.json` | `ac7251e53b30bed58f1d14d45ccd5d08f248e6be50ed56100cb44f73b545084e` |
