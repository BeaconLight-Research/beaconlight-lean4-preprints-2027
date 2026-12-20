# A Lean 4-Certified Sharp Uniform Enclosure of the Spin-2 Kerr Teukolsky–Starobinsky Constant

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ · `dru@drewgarman.dev`)
- **Date:** December 2026 (`v1.2`)
- **Zenodo DOI:** `10.5281/zenodo.24669305`
- **arXiv Categories:** `gr-qc` (primary), `math.AP` (cross-list)
- **MSC2020:** `83C57` (primary), `34L15`, `68V20` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)

## Main Theorem Statement

Let $\mathcal{C}_2(M, a, \omega, \ell, m)$ denote the radial spin-2 Teukolsky–Starobinsky constant for regular spin-weighted spheroidal eigenmodes on a subextremal Kerr spacetime ($M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $m, \ell \in \mathbb{Z}$, $\ell \ge \max(2, |m|)$) in the normalization of Teixeira da Costa and Casals (2021). Over the entire unbounded parameter and mode domain, the uniform infimum $b_* := \inf \mathcal{C}_2$ satisfies the strict rational enclosure
$$\frac{1505725059}{10^7} < b_* < \frac{1505725061}{10^7} \qquad (150.5725059 < b_* < 150.5725061),$$
an interval of width $2 \times 10^{-7}$, with the strict upper bound witnessed inside the open subextremal domain $|a| < M$ at $c = 92331/125000$, $u = c + 10^{-12}$, $(\ell, m) = (2, 2)$. Moreover, every regular mode with $c = a\omega \ge 0$ satisfying the extremal lower-envelope threshold $F(c, m, L) := B(c, m, L) + 144c^2 \le 1505725061/10^7$ lies in the critical sector $(\ell, m) = (2, 2)$ within $7386/10000 < c < 7387/10000$, and symmetrically every such mode with $c \le 0$ lies in $(\ell, m) = (2, -2)$ within $-7387/10000 < c < -7386/10000$.

## Prior Record

- R. Teixeira da Costa and M. Casals, *The Teukolsky–Starobinsky constants: facts and fictions*, Class. Quant. Grav. **38** (2021), 165016 (`arXiv:2102.06734`), whose Lemma 3.7 proved a uniform positive lower bound on $\mathcal{C}_2$ over all parameters and modes (including $|a| = M$) and reported numerical evidence near $150$.
- M. Casals and R. Teixeira da Costa, *Hidden spectral symmetries and mode stability of subextremal Kerr(-dS) black holes*, Commun. Math. Phys. **394** (2022), 797–832 (`arXiv:2105.13329`).

## Scope (Unconditional vs. Conditional)

- **Mathematical theorem (Theorem 1.1):** Unconditional across the entire unbounded subextremal Kerr parameter and mode domain ($M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $\ell \ge \max(2, |m|)$), combining the paper-level physical realization of the singular angular operator (Proposition 6.1) with the kernel-checked quantitative proof.
- **Formal Lean 4.33.1 theorem (`Kerr.floor_enclosure`):** Kernel-checked modulo the four-field `AngularSpectrum` interface (reflection, `B >= 0`, Rayleigh–Ritz comparison, and `RegularGround` witness), with all 13 modules (76 theorems/lemmas, 1,396 LOC) checked under `0 sorry`, `0 native_decide`, and standard kernel axioms only.

## Lean 4.33.1 and External Verification

The 13 Lean 4.33.1 modules and dual-language exact verifiers live in `pillars/01-kerr-spin2-bstar/verification/` of [`BeaconLight-Research/general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems) (pinned commit `86625c6524585074f5d77c1b6cf0b437450bf30f`, Zenodo `10.5281/zenodo.24669305`). The Lean build uses Lean 4.33.1 (`leanprover/lean4:v4.33.1`) and a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
# Run standalone symbolic + exact-rational verifier bundled in this directory
python3 verify_kerr_bstar.py

git clone https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems.git
cd general-relativity-black-hole-theorems/pillars/01-kerr-spin2-bstar/verification

# Re-elaborate all 13 Lean 4.33.1 modules from scratch
MATHLIB_PACKAGES=/path/to/mathlib-v4.33.1/.lake/packages ./check_lean.sh

# Run Python/SymPy and UBSan C++17/OpenSSL BIGNUM verifiers + mutation check
./check_verifiers.sh
```
