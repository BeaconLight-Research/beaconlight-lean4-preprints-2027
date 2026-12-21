# Universal Zero-Training 3D Geometric Scaling of Single-Mutant Fitness, Multi-Mutant Fitness, and Pairwise Epistasis Across 1.87 Million Experimental Protein Variants

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **License:** Manuscript `CC-BY-4.0`; verification code and summary data `MIT` (Open Public Good, zero patent tolls)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)

## Summary of Results (ProteinGym v1.3, 1,872,716 Experimental Variants)

- **Single-Mutant Scaling (159 assays, 413,106 variants):**
  - Overall macro Spearman scaling is monotonic (`deg_6A` `0.1264` → `deg_10A` `0.2203` → `deg_14A` `0.2303`), while Binding and Stability peak at $10\,\text{\AA}$.
  - Parameter-free `deg_14A + BLOSUM62`: macro Spearman $\rho = +0.3045$ (ROC AUC = `0.6791`), a `+45.8%` gain over BLOSUM62 alone (`+0.2088`) and `+92.6%` over AlphaFold pLDDT (`+0.1581`).
- **Zero-Shot Multi-Mutant Transfer (18 assays, 1,459,610 variants):**
  - Additive `deg_14A + BLOSUM62`: macro Spearman $\rho = +0.3232$, a `+77.6%` gain over additive BLOSUM62 (`+0.1820`).
- **Universal 3D Distance Law of Pairwise Epistasis (12/12 assays, 11/11 distinct proteins, 717,448 pairs):**
  - **12/12 assays** satisfy $\rho(-d_{ij}, |\epsilon_{ij}|) > 0$ and $R_{10/20} > 1$ (one-sided $p = 2^{-12} = 2.44 \times 10^{-4}$, two-sided $p = 4.88 \times 10^{-4}$).
  - Deduplicating the two human KRAS assays (`RASK_HUMAN_Weng_2022_binding-DARPin_K55` and `RASK_HUMAN_Weng_2022_abundance`), **11/11 distinct proteins** satisfy the same law (one-sided $p = 2^{-11} = 4.88 \times 10^{-4}$, two-sided $p = 9.77 \times 10^{-4}$).
  - Mean near-to-far enrichment $1.587\times$, peaking at $3.193\times$ ($\rho = +0.2708$) in human KRAS–DARPin K55 binding.

## Scope

- Evaluates `159 / 217` official ProteinGym v1.3 single-mutant assays (`58` omitted solely for missing/mismatched PDB chain lengths) and `18` multi-mutant assays (`12` double-mutant epistasis assays).
- `verify_proteingym_epistasis_law.py` verifies all cohort-level macro averages, BLOSUM62 gains, and sign tests from the archived summary JSON (`proteingym_epistasis_summary_data.json`) under `-O`-safe checks (zero bare `assert`s), rather than re-parsing 1.87M raw CSV rows and PDB files.

## Independent Reproduction

```bash
# 1. Verify SHA-256 checksums
shasum -a 256 -c SHA256SUMS.txt

# 2. Run standalone zero-dependency Python verifier (-O safe + mandatory negative mutation control)
python3 -B -O verify_proteingym_epistasis_law.py
python3 -B -O verify_proteingym_epistasis_law.py --mutate   # exits 1

# 3. Recompile manuscript
tectonic main.tex
```
