# Certified Quasinormal Mode Enclosures and Strong Cosmic Censorship in Charged and Rotating de Sitter Black Holes

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ · `dru@drewgarman.dev`)
- **Date:** December 2026 (`v2.1`)
- **Canonical Preprint Archive:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-01-qnm-scc/`)
- **Companion Verification Repo:** `https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems` (pinned commit `86625c6524585074f5d77c1b6cf0b437450bf30f`)
- **arXiv Categories:** `gr-qc` (primary), `math-ph` (cross-list)
- **MSC2020:** `83C57` (primary), `34L15`, `68V20` (secondary)
- **Manuscript & Bundled Verifier:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex) · [`verify_qnm_scc.py`](verify_qnm_scc.py)

## Main Theorem Statements

1. **RNdS scalar $\ell=1$ existence and spectral gap bound (Study 1):** On the stated closed two-parameter Reissner–Nordström–de Sitter (RNdS) rectangle, opposite-sign determinant enclosures certify the **existence** of a purely damped de Sitter-family $\ell=1$ neutral scalar quasinormal mode in $(159/5000, 67/2000)$, upper-bounding the exterior scalar spectral gap ratio by $\beta_{\mathrm{gap}} < 0.3321049 < 1/3$ while the eikonal photon-sphere Lyapunov ratio bound $\beta_{\mathrm{eik}} := \lambda_{\mathrm{ph}}/(2\kappa_-)$ exceeds $1/2$ (an eikonal Lyapunov bound, not a certified photon-sphere QNM).
2. **KNdS transverse $\beta_1 = 1/2$ crossing (Study 2):** On the refined Kerr–Newman–de Sitter (KNdS) horizon fiber $|b - 57/64| \le 2^{-41}$, $|d| \le 2^{-41}$, the unique simple transmitted dipole crossing spin satisfies
   $$14880698 < 2^{26} a_*(b, d) < 14880699$$
   with certified secant slope in $(1/4, 7/25)$.
3. **RNdS $\ell=2$ and 36-mode $\Phi_\pm$/scalar enclosures (Studies 3–4):** On the stated near-extremal RNdS boxes, dual-number derivative bounds ($\partial_s \mathcal{D} \neq 0$) certify a **unique simple** purely damped de Sitter-family quasinormal mode ($s_S/\sqrt{h} \approx 1.000\,\ell$, $s_{\Phi_\pm}/\sqrt{h} \approx 1.000\,(\ell+1)$ on Slice A) in each bracket with nonzero interior Cauchy-horizon transmission $\mathcal{J} \neq 0$, establishing the Slice B SCC window $\beta_S < 1/2 < \beta_{\Phi_+} < \beta_{\Phi_-}$, the $\ell=2$ higher-window inversion, three-slice ordering $\beta_A < \beta_B < \beta_C$, and the $10^{-5}$ cross-$\ell$ proximity ladder.
4. **KdS 16-mode spin-$s$ hierarchy (Study 5):** Across all 16 modes $(s, \ell, m)$ with $s \in \{0, \pm 1, \pm 2\}$, $\ell \in \{1, 2\}$, $|s| \le \ell$, $m \in \{+1, -1\}$, nested Schur/Rouché isolation certifies the spin-$s$ spectral hierarchy and Zeeman splitting on the stated closed $(\epsilon, a)$ boxes.

## Prior Record

- V. Cardoso, J. L. Costa, K. Destounis, P. Hintz, and A. Jansen, *Quasinormal modes and Strong Cosmic Censorship*, Phys. Rev. Lett. **120** (2018), 031103 (`arXiv:1711.10502`).
- O. J. C. Dias, H. S. Reall, and J. E. Santos, *Strong cosmic censorship: taking the rough with the smooth*, JHEP **10** (2018), 001 (`arXiv:1808.02895`, coupled Einstein–Maxwell perturbations).
- O. J. C. Dias, H. S. Reall, and J. E. Santos, *Strong cosmic censorship for charged de Sitter black holes with a charged scalar field*, Class. Quant. Grav. **36** (2019), 045005 (`arXiv:1808.04832`).
- H. Motohashi and S. Noda, *Exact solution for wave scattering from black holes: Formulation*, Prog. Theor. Exp. Phys. **2021** (2021), 083E03 (footnote 2, first noting the STU Eq. (3.1) sign erratum independently verified here).

Those studies established the floating-point QNM picture for RNdS and KNdS; this preprint replaces floating-point root-finding with outward-rounded $2^{-120}$ integer-dyadic certificates and Lean 4.33.1 algebraic lemmas.

## Scope (Unconditional vs. Conditional)

- **Two-layer trust boundary** on the explicitly stated closed parameter boxes (Section 1): (i) zero-float outward-rounded $2^{-120}$ integer-dyadic shooting and Rouché contour margins (`python3 -I -S`), and (ii) five Lean 4.33.1 modules (55 theorems, 550 LOC, `0 sorry`, `0 native_decide`, standard kernel axioms only). Analytic continuation, Rouché's theorem, and enclosure membership are paper-level or Layer 1 steps.
- **Outside scope:** Parameter regimes outside the stated closed boxes, global all-mode spectral gap lower bounds, and nonlinear SCC verdicts are not claimed.

## Bundled Standalone Verifier

This directory includes a self-contained zero-float $2^{-120}$ dyadic verifier [`verify_qnm_scc.py`](verify_qnm_scc.py) (AST zero-float gated, standard library only) certifying the 36-mode RNdS $\Phi_\pm$/scalar landscape (Study 4), with `--alt` replay and 26-control `--mutate` negative-control suite:

```bash
python3 -I -S verify_qnm_scc.py          # default certificate (exit 0)
python3 -I -S verify_qnm_scc.py --alt    # alternate series order / box / matching point (exit 0)
python3 -I -S verify_qnm_scc.py --mutate # 26/26 corrupted controls rejected (exit 1)
```

## Lean 4.33.1 and Dyadic Verification

All five companion Lean 4.33.1 modules and dyadic verification scripts are archived in [`BeaconLight-Research/general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems) (pinned commit `86625c6524585074f5d77c1b6cf0b437450bf30f`; per-study commands from the repository root):

```bash
git clone https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems.git
cd general-relativity-black-hole-theorems

# Study 1 (RNdS scalar l=1; default certificate only, no CLI flags; Lean uses Mathlib via Lake)
python3 -I -S pillars/03-scc-rnds-qnm/verify.py
(cd pillars/03-scc-rnds-qnm && lake update && lake exe cache get && lake env lean -DwarningAsError=true NeumannTail.lean)

# Study 2 (KNdS dipole crossing; Std-only Lean 4.33.1)
python3 -I -S fusions/10-knds-scc-dipole-crossing/verify_knds_scc.py
python3 -I -S fusions/10-knds-scc-dipole-crossing/verify_knds_scc.py --alt
lean -DwarningAsError=true fusions/10-knds-scc-dipole-crossing/Challenge/Basic.lean

# Study 3 (RNdS l=2 spin-s hierarchy; Std-only Lean 4.33.1)
python3 -I -S fusions/13-rnds-spin-hierarchy/verify_gr12_spin_qnm.py
python3 -I -S fusions/13-rnds-spin-hierarchy/verify_gr12_spin_qnm.py --alt
lean -DwarningAsError=true fusions/13-rnds-spin-hierarchy/Challenge/Basic.lean

# Study 4 (RNdS 36-mode coupled Phi_+/-; Std-only Lean 4.33.1)
python3 -I -S fusions/15-rnds-electromagnetic-gravitational-scc/verify_gr15_rnds_phi.py
python3 -I -S fusions/15-rnds-electromagnetic-gravitational-scc/verify_gr15_rnds_phi.py --alt
lean -DwarningAsError=true fusions/15-rnds-electromagnetic-gravitational-scc/Challenge/Basic.lean

# Study 5 (KdS 16-mode spin-s hierarchy; Std-only Lean 4.33.1)
python3 -I -S fusions/14-kds-spin-hierarchy/verify_gr14_kds_spin.py
python3 -I -S fusions/14-kds-spin-hierarchy/verify_gr14_kds_spin.py --alt
lean -DwarningAsError=true fusions/14-kds-spin-hierarchy/Challenge/Basic.lean
```
