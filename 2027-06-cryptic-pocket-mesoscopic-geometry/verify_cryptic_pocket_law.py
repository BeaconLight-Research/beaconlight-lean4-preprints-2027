#!/usr/bin/env python3
"""Standalone zero-dependency verifier (-O safe: zero assert statements) for:
'Mesoscopic Opposite-Wall Cone Geometry Predicts Cryptic Binding Sites
 Without Training or Molecular Dynamics' (CC-BY-4.0 / MIT).

1. Independently recomputes CryptoBench (978 experimental apo PDBs, 337,431 residues)
   per-protein mean/median ROC AUCs, AUPRCs, per-structure mean radius curve (6A -> 26A),
   and deterministic two-sided paired sign-flip permutation p-values (B=10,000) against
   raw crystallographic B-factors from `cryptobench_per_protein`.
2. Checks stored aggregate benchmark summary records (`pocketminer_pooled`,
   `w38a_gnm_allatom_upgrade`, `w42a_anm_multiscale_upgrade`, `w44a_anm_n750_upgrade`),
   including inferential permutation p-values (`p_vs_pocket_cone_phys`, `p_vs_w42a`).
"""
import json, pathlib, random, statistics, sys

HERE = pathlib.Path(__file__).resolve().parent
DATA = json.loads((HERE / "cryptic_pocket_summary_data.json").read_text(encoding="utf-8"))
MUTATE = "--mutate" in sys.argv


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        raise SystemExit(1)


rows = DATA["cryptobench_per_protein"]
pm = DATA["pocketminer_pooled"]

if MUTATE:
    DATA["w44a_anm_n750_upgrade"]["cryptobench_full"]["mean_roc_auc"]["anm_plus_gnm_cone"] -= 0.05
    DATA["w44a_anm_n750_upgrade"]["cryptobench_pure_anm"]["p_vs_w42a"]["anm_plus_gnm_cone"] = 0.95
    print("[MUTATE] Perturbed anm_plus_gnm_cone mean_roc_auc (-0.05) and pure-ANM p_vs_w42a (-> 0.95); expect exit 1")

require(len(rows) == 978, f"Expected 978 CryptoBench apo structures, got {len(rows)}")
total_res = sum(r["n_res"] for r in rows)
total_pos = sum(r["n_pos"] for r in rows)
require(total_res == 337431, f"Expected 337431 residues, got {total_res}")
require(total_pos == 17122, f"Expected 17122 positive residues, got {total_pos}")


def paired_signflip_p(vals, ref_vals, B=10000, seed=20261236):
    diffs = [a - b for a, b in zip(vals, ref_vals)]
    obs = abs(sum(diffs) / len(diffs))
    rng = random.Random(seed)
    ge = 0
    for _ in range(B):
        s = sum(d if rng.getrandbits(1) else -d for d in diffs) / len(diffs)
        if abs(s) >= obs:
            ge += 1
    return (ge + 1) / (B + 1)


bf = [r["b_factor"] for r in rows]
metrics = [
    ("b_factor",             0.5105, 0.4989),
    ("deg_6A",               0.4810, 0.4782),
    ("deg_10A",              0.5269, 0.5368),
    ("deg_14A",              0.5606, 0.5633),
    ("deg_18A",              0.5880, 0.6040),
    ("deg_22A",              0.6076, 0.6260),
    ("deg_26A",              0.6202, 0.6350),
    ("shell_excess_18_10",   0.5960, 0.6098),
    ("shell_excess_22_10",   0.6146, 0.6350),
    ("cleft_concavity_22_8", 0.6051, 0.5991),
    ("opposite_wall_mass",   0.6137, 0.6221),
    ("pocket_cone_phys",     0.6318, 0.6420),
]

print(f"=== CryptoBench Recomputed Per-Protein Verification (n={len(rows)} PDBs, {total_res:,} residues, {total_pos:,} cryptic) ===")
for key, exp_mean, exp_med in metrics:
    vals = [r[key] for r in rows]
    m = round(statistics.mean(vals), 4)
    med = round(statistics.median(vals), 4)
    p = paired_signflip_p(vals, bf, B=10000) if key != "b_factor" else 1.0
    require(abs(m - exp_mean) <= 1e-4, f"{key} mean mismatch: {m} vs {exp_mean}")
    require(abs(med - exp_med) <= 1e-4, f"{key} median mismatch: {med} vs {exp_med}")
    print(f"  {key:22s}: mean_AUC={m:.4f} (med={med:.4f}) | p_vs_bfac={p:.5f}")

# Verify AUPRC summary (recomputed from per-protein rows)
auprc_checks = [
    ("auprc_bfac",      0.0980),
    ("auprc_sh18",      0.1322),
    ("auprc_sh22",      0.1532),
    ("auprc_opp",       0.1287),
    ("auprc_cone_phys", 0.1637),
]
for key, exp_pr in auprc_checks:
    m_pr = round(statistics.mean(r[key] for r in rows), 4)
    require(abs(m_pr - exp_pr) <= 1e-4, f"{key} AUPRC mismatch: {m_pr} vs {exp_pr}")
print("  AUPRC checks: PASS (b_factor=0.0980 -> pocket_cone_phys=0.1637)")

# Verify stored PocketMiner dual-benchmark pooled record (33/35 test proteins, 1,623 residues, B-factor excluded)
require(pm["proteins_matched"] == 33, f"Expected 33 PocketMiner structures, got {pm['proteins_matched']}")
require(pm["labeled_residues"] == 1623, f"Expected 1623 PocketMiner residues, got {pm['labeled_residues']}")
require(pm["positive_residues"] == 563 and pm["negative_residues"] == 1060, "PocketMiner pos/neg counts mismatch")
require(pm["pooled_roc_auc"]["deg_6A"] == 0.4924, "PocketMiner deg_6A ROC AUC mismatch")
require(pm["pooled_roc_auc"]["opposite_wall_mass"] == 0.8450, "PocketMiner opposite_wall_mass ROC AUC mismatch")
require(pm["pooled_pr_auc"]["opposite_wall_mass"] == 0.7308, "PocketMiner opposite_wall_mass PR-AUC mismatch")
require(pm["pooled_roc_auc"]["pocket_cone_phys"] == 0.8288, "PocketMiner pocket_cone_phys ROC AUC mismatch")
require(pm["pooled_pr_auc"]["pocket_cone_phys"] == 0.7570, "PocketMiner pocket_cone_phys PR-AUC mismatch")
print(f"=== PocketMiner Stored Aggregate Verification (n={pm['proteins_matched']}/35, {pm['labeled_residues']} residues) ===")
print(f"  opposite_wall_mass: ROC_AUC={pm['pooled_roc_auc']['opposite_wall_mass']:.4f}, PR_AUC={pm['pooled_pr_auc']['opposite_wall_mass']:.4f}")
print(f"  pocket_cone_phys  : ROC_AUC={pm['pooled_roc_auc']['pocket_cone_phys']:.4f}, PR_AUC={pm['pooled_pr_auc']['pocket_cone_phys']:.4f}")

# Verify stored Wave-38A GNM Fluctuation-Dissipation aggregate record + inferential p-value
w38 = DATA["w38a_gnm_allatom_upgrade"]
require(w38["cryptobench"]["mean_roc_auc"]["cone_plus_gnm_anti"] == 0.6436, "w38a CB mean_roc_auc mismatch")
require(w38["cryptobench"]["pooled_roc_auc"]["cone_plus_gnm_anti"] == 0.6720, "w38a CB pooled_roc_auc mismatch")
require(w38["cryptobench"]["mean_auprc"]["cone_plus_gnm_anti"] == 0.1809, "w38a CB mean_auprc mismatch")
require(w38["cryptobench"]["p_vs_pocket_cone_phys"]["cone_plus_gnm_anti"] == 0.0001, "w38a CB p_vs_pocket_cone_phys mismatch")
require(w38["pocketminer"]["pooled_roc_auc"]["cone_plus_gnm_anti"] == 0.8522, "w38a PM pooled_roc_auc mismatch")
require(w38["pocketminer"]["pooled_pr_auc"]["cone_plus_gnm_anti"] == 0.7949, "w38a PM pooled_pr_auc mismatch")
print(f"  cone_plus_gnm_anti: CB pool_AUC={w38['cryptobench']['pooled_roc_auc']['cone_plus_gnm_anti']:.4f}, AUPRC={w38['cryptobench']['mean_auprc']['cone_plus_gnm_anti']:.4f} | PM pool_AUC={w38['pocketminer']['pooled_roc_auc']['cone_plus_gnm_anti']:.4f}, PR_AUC={w38['pocketminer']['pooled_pr_auc']['cone_plus_gnm_anti']:.4f}")

# Verify stored Wave-42A multiscale GNM + ANM aggregate record
w42 = DATA["w42a_anm_multiscale_upgrade"]
require(w42["cryptobench"]["mean_roc_auc"]["gnm13_all_plus_cone"] == 0.6518, "w42a CB mean_roc_auc mismatch")
require(w42["cryptobench"]["pooled_roc_auc"]["gnm13_all_plus_cone"] == 0.6807, "w42a CB pooled_roc_auc mismatch")
require(w42["cryptobench"]["mean_auprc"]["gnm13_all_plus_cone"] == 0.1859, "w42a CB mean_auprc mismatch")
require(w42["pocketminer"]["pooled_roc_auc"]["anm_dir_open"] == 0.8635, "w42a PM anm_dir_open mismatch")
require(w42["pocketminer"]["pooled_pr_auc"]["cone_plus_anm_gnm"] == 0.8164, "w42a PM cone_plus_anm_gnm PR-AUC mismatch")
print(f"  anm_dir_open      : PM pool_AUC={w42['pocketminer']['pooled_roc_auc']['anm_dir_open']:.4f} (99.25% ratio vs 0.87) | cone_plus_anm_gnm PR={w42['pocketminer']['pooled_pr_auc']['cone_plus_anm_gnm']:.4f}")
print(f"  gnm13_all_plus_cone: CB mean_AUC={w42['cryptobench']['mean_roc_auc']['gnm13_all_plus_cone']:.4f}, pool_AUC={w42['cryptobench']['pooled_roc_auc']['gnm13_all_plus_cone']:.4f}, AUPRC={w42['cryptobench']['mean_auprc']['gnm13_all_plus_cone']:.4f}")

# Verify stored Wave-44A ANM N<=750 full + pure-ANM upgrade + inferential p_vs_w42a
w44 = DATA["w44a_anm_n750_upgrade"]
require(w44["anm_max_n"] == 750, f"Expected anm_max_n == 750, got {w44['anm_max_n']}")
cb_full = w44["cryptobench_full"]
require(cb_full["proteins"] == 978 and cb_full["residues"] == 337431, "w44a cb_full counts mismatch")
require(cb_full["mean_roc_auc"]["anm_plus_gnm_cone"] == 0.6537, "w44a cb_full mean_roc_auc mismatch")
require(cb_full["median_roc_auc"]["anm_plus_gnm_cone"] == 0.6654, "w44a cb_full median_roc_auc mismatch")
require(cb_full["pooled_roc_auc"]["anm_plus_gnm_cone"] == 0.6827, "w44a cb_full pooled_roc_auc mismatch")
require(cb_full["mean_auprc"]["anm_plus_gnm_cone"] == 0.1973, "w44a cb_full mean_auprc mismatch")
cb_pure = w44["cryptobench_pure_anm"]
require(cb_pure["proteins"] == 936 and cb_pure["residues"] == 298354, "w44a cb_pure counts mismatch")
require(cb_pure["mean_roc_auc"]["anm_plus_gnm_cone"] == 0.6525, "w44a cb_pure mean_roc_auc mismatch")
require(cb_pure["median_roc_auc"]["anm_plus_gnm_cone"] == 0.6579, "w44a cb_pure median_roc_auc mismatch")
require(cb_pure["pooled_roc_auc"]["anm_plus_gnm_cone"] == 0.6798, "w44a cb_pure pooled_roc_auc mismatch")
require(cb_pure["mean_auprc"]["anm_plus_gnm_cone"] == 0.2017, "w44a cb_pure mean_auprc mismatch")
require(cb_pure["p_vs_w42a"]["anm_plus_gnm_cone"] == 0.0087, f"w44a cb_pure p_vs_w42a mismatch: {cb_pure['p_vs_w42a']['anm_plus_gnm_cone']}")
require(w44["pocketminer"]["pooled_roc_auc"]["anm_wide_open"] == 0.8677, "w44a PM anm_wide_open ROC AUC mismatch")
require(w44["pocketminer"]["pooled_pr_auc"]["anm_wide_open"] == 0.7995, "w44a PM anm_wide_open PR-AUC mismatch")
print(f"  anm_plus_gnm_cone : CB full (978) mean_AUC={cb_full['mean_roc_auc']['anm_plus_gnm_cone']:.4f}, pool_AUC={cb_full['pooled_roc_auc']['anm_plus_gnm_cone']:.4f}, AUPRC={cb_full['mean_auprc']['anm_plus_gnm_cone']:.4f}")
print(f"  anm_plus_gnm_cone : CB pure-ANM (936, L<=750) mean_AUC={cb_pure['mean_roc_auc']['anm_plus_gnm_cone']:.4f}, pool_AUC={cb_pure['pooled_roc_auc']['anm_plus_gnm_cone']:.4f}, AUPRC={cb_pure['mean_auprc']['anm_plus_gnm_cone']:.4f}, p_vs_w42a={cb_pure['p_vs_w42a']['anm_plus_gnm_cone']:.4f}")

print("\nALL CRYPTOBENCH + POCKETMINER + GNM-FDT + ANM-N750 CHECKS: PASS")
