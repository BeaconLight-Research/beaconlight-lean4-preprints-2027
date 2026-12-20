# Mesoscopic Opposite-Wall Cone Geometry and Elastic Normal-Mode Anti-Correlation Predict Cryptic Binding Sites Without Training or Molecular Dynamics

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **License:** Manuscript `CC-BY-4.0`; verification code and summary data `MIT` (Open Public Good, zero patent tolls)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)

## Summary of Results

- **Folding@home PocketMiner (33/35 apo test structures, 1,623 labeled residues, B-factors excluded):**
  - Static opposite-wall cone mass (`opposite_wall_mass`): pooled ROC AUC = `0.8450`, PR-AUC = `0.7308`.
  - Parameter-free 3D ANM directional opening (`anm_dir_open`): pooled ROC AUC = `0.8635` (`anm_wide_open`: `0.8677`, `99.25%` of MD-trained PocketMiner's `0.87`), PR-AUC = `0.8164` (`cone_plus_anm_gnm`).
- **Full CryptoBench Corpus (978 fresh RCSB apo structures, 337,431 residues, 17,122 cryptic):**
  - Immediate crowding (`deg_6A`): mean ROC AUC = `0.4810` ($p = 0.00030$ vs. $B$-factor); raw crystallographic $B$-factor: mean = `0.5105`, pooled = `0.5018`.
  - Static-only zero-parameter composite (`pocket_cone_phys`): mean ROC AUC = `0.6318`, pooled = `0.6586`, mean AUPRC = `0.1637` ($p = 0.00010$).
  - Parameter-free ANM+GNM composite (`anm_plus_gnm_cone`): mean ROC AUC = `0.6537` (median `0.6654`), pooled = `0.6827`, mean per-protein AUPRC = `0.1973` ($p = 0.00010$).
  - Pure-ANM subset ($L \le 750$, `936/978` structures, `298,354` residues; `42` longer chains fall back to `gnm13_all_plus_cone`): mean ROC AUC = `0.6525`, pooled = `0.6798`, mean AUPRC = `0.2017`.

## Independent Reproduction

```bash
# 1. Verify SHA-256 checksums
shasum -a 256 -c SHA256SUMS.txt

# 2. Run standalone zero-dependency Python verifier (+ mandatory negative mutation control)
python3 verify_cryptic_pocket_law.py
python3 verify_cryptic_pocket_law.py --mutate   # exits 1

# 3. Recompile manuscript
tectonic main.tex
```
