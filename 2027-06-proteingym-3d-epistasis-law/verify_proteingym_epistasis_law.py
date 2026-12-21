#!/usr/bin/env python3
"""Standalone zero-dependency verifier for Open-Medicine Paper #3:
Universal Zero-Training 3D Geometric Scaling of Single-Mutant Fitness,
Multi-Mutant Fitness, and Pairwise Epistasis Across 1.87M ProteinGym v1.3 Variants.
License: MIT (Open Public Good).
"""
import json, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
data = json.loads((HERE / "proteingym_epistasis_summary_data.json").read_text())
MUTATE = "--mutate" in sys.argv

if MUTATE:
    data["double_mutant_epistasis"]["per_assay"][0]["near_to_far_epistasis_ratio"] = 0.5
    print("[MUTATE] Perturbed per_assay[0].near_to_far_epistasis_ratio -> 0.5 (expect failure)")

# 1. Verify single-mutant totals, per-category Table 1 rows, and macro gain over BLOSUM62
s = data["single_mutant"]
if not (s["assays_evaluated"] == 159): raise AssertionError('Assertion failed')
if not (s["total_single_mutants"] == 413106): raise AssertionError('Assertion failed')
cat_assays = sum(v["n_assays"] for v in s["by_official_category"].values())
cat_muts   = sum(v["n_mutants"] for v in s["by_official_category"].values())
if not (cat_assays == 159): raise AssertionError(f"Expected 159 assays, got {cat_assays}")
if not (cat_muts == 413106): raise AssertionError(f"Expected 413106 mutants, got {cat_muts}")
expected_cats = {
    "Activity":          (39, 111719, 0.3331, 0.6958),
    "Binding":           (11,  27642, 0.2873, 0.6624),
    "Expression":        (17,  55261, 0.3765, 0.7100),
    "OrganismalFitness": (54, 211250, 0.3255, 0.6894),
    "Stability":         (38,   7234, 0.2179, 0.6382),
}
for cname, (na, nm, sp, auc) in expected_cats.items():
    row = s["by_official_category"][cname]
    if not (row["n_assays"] == na and row["n_mutants"] == nm): raise AssertionError('Assertion failed')
    if not (abs(row["mean_spearman"]["deg_14A_blosum"] - sp) < 1e-4): raise AssertionError('Assertion failed')
    if not (abs(row["mean_roc_auc"]["deg_14A_blosum"] - auc) < 1e-4): raise AssertionError('Assertion failed')
if not (abs(s["by_official_category"]["Binding"]["mean_spearman"]["multiscale_phys_blosum"] - 0.3067) < 1e-4): raise AssertionError('Assertion failed')
if not (abs(s["by_official_category"]["Binding"]["mean_roc_auc"]["multiscale_phys_blosum"] - 0.6691) < 1e-4): raise AssertionError('Assertion failed')
gain_single = (s["overall_macro_spearman"]["deg_14A_blosum"] / s["overall_macro_spearman"]["blosum62"] - 1.0) * 100.0
if not (abs(gain_single - 45.8333) < 0.1): raise AssertionError(f"Single gain mismatch: {gain_single}")

# 2. Verify multi-mutant totals and macro averages from per-assay list
m = data["multi_mutant"]
per_m = m["per_assay"]
if not (len(per_m) == 18): raise AssertionError('Assertion failed')
if not (sum(x["n_multis"] for x in per_m) == 1459610): raise AssertionError('Assertion failed')
mean_d14 = sum(x["spearman_deg14"] for x in per_m) / len(per_m)
mean_b62 = sum(x["spearman_b62"] for x in per_m) / len(per_m)
mean_cmb = sum(x["spearman_deg14_b62"] for x in per_m) / len(per_m)
if not (abs(mean_d14 - 0.3055) < 1e-3): raise AssertionError('Assertion failed')
if not (abs(mean_b62 - 0.1820) < 1e-3): raise AssertionError('Assertion failed')
if not (abs(mean_cmb - 0.3232) < 1e-3): raise AssertionError('Assertion failed')
gain_multi = (mean_cmb / mean_b62 - 1.0) * 100.0
if not (abs(gain_multi - 77.6) < 0.2): raise AssertionError('Assertion failed')

# 3. Verify 12/12 double-mutant epistasis 3D distance law + 11/11 distinct-protein sign test
e = data["double_mutant_epistasis"]
per_e = e["per_assay"]
if not (len(per_e) == 12): raise AssertionError('Assertion failed')
if not (sum(x["n_doubles"] for x in per_e) == 717448): raise AssertionError('Assertion failed')
if not (sum(x["n_near_10A"] for x in per_e) == 183238): raise AssertionError('Assertion failed')
if not (sum(x["n_far_20A"] for x in per_e) == 113315): raise AssertionError('Assertion failed')
if not (all(x["spearman_neg_dist_vs_epistasis"] > 0 for x in per_e)): raise AssertionError('Assertion failed')
if not (all(x["near_to_far_epistasis_ratio"] > 1.0 for x in per_e)): raise AssertionError('Assertion failed')
proteins = {"_".join(x["dms_id"].split("_")[:2]) for x in per_e}
if not (len(proteins) == 11): raise AssertionError(f"Expected 11 distinct proteins (2 KRAS assays), got {len(proteins)}")
p_assay_1s = 2 ** (-len(per_e))
p_prot_1s = 2 ** (-len(proteins))
mean_rho = sum(x["spearman_neg_dist_vs_epistasis"] for x in per_e) / len(per_e)
mean_rat = sum(x["near_to_far_epistasis_ratio"] for x in per_e) / len(per_e)
if not (abs(mean_rho - 0.1092) < 1e-3): raise AssertionError('Assertion failed')
if not (abs(mean_rat - 1.587) < 1e-3): raise AssertionError('Assertion failed')
kras = [x for x in per_e if x["dms_id"] == "RASK_HUMAN_Weng_2022_binding-DARPin_K55"][0]
if not (abs(kras["near_to_far_epistasis_ratio"] - 3.193) < 1e-3): raise AssertionError('Assertion failed')

total_variants = cat_muts + sum(x["n_multis"] for x in per_m)
if not (total_variants == 1872716): raise AssertionError('Assertion failed')
print(f"PASS: 1,872,716 ProteinGym v1.3 variants verified | single +45.8% ({s['overall_macro_spearman']['deg_14A_blosum']:.4f}) | multi +77.6% ({mean_cmb:.4f}) | epistasis 12/12 assays (p={p_assay_1s:.6f}) / 11/11 proteins (p={p_prot_1s:.6f}, {mean_rat:.3f}x, KRAS {kras['near_to_far_epistasis_ratio']:.3f}x)")
