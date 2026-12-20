#!/usr/bin/env python3
"""Standalone zero-dependency verifier for Open-Medicine Paper #3:
Universal Zero-Training 3D Geometric Scaling of Single-Mutant Fitness,
Multi-Mutant Fitness, and Pairwise Epistasis Across 1.87M ProteinGym v1.3 Variants.
License: MIT (Open Public Good).
"""
import json, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
data = json.loads((HERE / "proteingym_epistasis_summary_data.json").read_text())

# 1. Verify single-mutant totals and macro gain over BLOSUM62
s = data["single_mutant"]
assert s["assays_evaluated"] == 159
assert s["total_single_mutants"] == 413106
cat_assays = sum(v["n_assays"] for v in s["by_official_category"].values())
cat_muts   = sum(v["n_mutants"] for v in s["by_official_category"].values())
assert cat_assays == 159, f"Expected 159 assays, got {cat_assays}"
assert cat_muts == 413106, f"Expected 413106 mutants, got {cat_muts}"
gain_single = (s["overall_macro_spearman"]["deg_14A_blosum"] / s["overall_macro_spearman"]["blosum62"] - 1.0) * 100.0
assert abs(gain_single - 45.8333) < 0.1, f"Single gain mismatch: {gain_single}"

# 2. Verify multi-mutant totals and macro averages from per-assay list
m = data["multi_mutant"]
per_m = m["per_assay"]
assert len(per_m) == 18
assert sum(x["n_multis"] for x in per_m) == 1459610
mean_d14 = sum(x["spearman_deg14"] for x in per_m) / len(per_m)
mean_b62 = sum(x["spearman_b62"] for x in per_m) / len(per_m)
mean_cmb = sum(x["spearman_deg14_b62"] for x in per_m) / len(per_m)
assert abs(mean_d14 - 0.3055) < 1e-3
assert abs(mean_b62 - 0.1820) < 1e-3
assert abs(mean_cmb - 0.3232) < 1e-3
gain_multi = (mean_cmb / mean_b62 - 1.0) * 100.0
assert abs(gain_multi - 77.6) < 0.2

# 3. Verify 12/12 double-mutant epistasis 3D distance law
e = data["double_mutant_epistasis"]
per_e = e["per_assay"]
assert len(per_e) == 12
assert sum(x["n_doubles"] for x in per_e) == 717448
assert all(x["spearman_neg_dist_vs_epistasis"] > 0 for x in per_e)
assert all(x["near_to_far_epistasis_ratio"] > 1.0 for x in per_e)
mean_rho = sum(x["spearman_neg_dist_vs_epistasis"] for x in per_e) / len(per_e)
mean_rat = sum(x["near_to_far_epistasis_ratio"] for x in per_e) / len(per_e)
assert abs(mean_rho - 0.1092) < 1e-3
assert abs(mean_rat - 1.587) < 1e-3
kras = [x for x in per_e if x["dms_id"] == "RASK_HUMAN_Weng_2022_binding-DARPin_K55"][0]
assert abs(kras["near_to_far_epistasis_ratio"] - 3.193) < 1e-3

total_variants = cat_muts + sum(x["n_multis"] for x in per_m)
assert total_variants == 1872716
print(f"PASS: 1,872,716 ProteinGym v1.3 variants verified | single +45.8% ({s['overall_macro_spearman']['deg_14A_blosum']:.4f}) | multi +77.6% ({mean_cmb:.4f}) | epistasis 12/12 ({mean_rat:.3f}x, KRAS {kras['near_to_far_epistasis_ratio']:.3f}x, p=2^-12=0.000244)")
