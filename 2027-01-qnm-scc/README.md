# Certified Quasinormal Mode Enclosures and Strong Cosmic Censorship in Charged and Rotating de Sitter Black Holes

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `gr-qc` (primary), `math-ph` (cross-list)
- **MSC2020:** `83C57` (primary), `34L15`, `68V20` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)

## Main Theorem Statements

1. **RNdS scalar $\ell=1$ and 36-mode $\Phi_\pm$/scalar enclosures:** On the stated closed horizon-parameter rectangles for Reissner–Nordström–de Sitter (RNdS), each mode admits a unique simple purely damped quasinormal mode in its certified bracket with fixed-sign $\partial_s \mathcal{D} \neq 0$.
2. **KNdS transverse $\beta_1 = 1/2$ crossing:** On the refined Kerr–Newman–de Sitter (KNdS) horizon fiber $|b - 57/64| \le 2^{-41}$, $|d| \le 2^{-41}$, the unique crossing spin satisfies
   $$14880698 < 2^{26} a_*(b, d) < 14880699$$
   with certified non-vanishing secant slope across the crossing interval.
3. **KdS 16-mode spin-$s$ hierarchy:** Across all 16 modes $(s, \ell, m)$ with $s \in \{0, \pm 1, \pm 2\}$, $\ell \in \{1, 2\}$, $|s| \le \ell$, $m \in \{+1, -1\}$, certified enclosures establish the spin-$s$ spectral hierarchy and Zeeman splitting on the stated closed $(\epsilon, a)$ box.

## Prior Record

- V. Cardoso, J. L. Costa, K. Destounis, P. Hintz, and A. Jansen, *Quasinormal modes and Strong Cosmic Censorship*, Phys. Rev. Lett. **120** (2018), 031103.
- O. J. C. Dias, H. S. Reall, and J. E. Santos, *Strong cosmic censorship for charged de Sitter black holes with a charged scalar field*, Class. Quant. Grav. **36** (2019), 045005.

Those studies established the floating-point QNM picture for RNdS and KNdS; this preprint replaces floating-point root-finding with outward-rounded $2^{-120}$ integer-dyadic certificates and Lean 4.33.1 algebraic lemmas.

## Scope (Unconditional vs. Conditional)

- **Unconditional** on the explicitly stated closed parameter boxes under the two-layer trust boundary documented in Section 1: (i) zero-float outward-rounded $2^{-120}$ integer-dyadic shooting and Rouché contour margins (`python3 -I -S`), and (ii) five Lean 4.33.1 modules (55 theorems, 550 LOC, `0 sorry`, `0 native_decide`, standard kernel axioms only).
- **Outside scope:** Parameter regimes outside the stated closed boxes are not claimed.

## Lean 4.33.1 Verification

The five companion Lean 4.33.1 modules and dyadic verification scripts are archived in [`BeaconLight-Research/general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems):

```bash
git clone https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems.git
cd general-relativity-black-hole-theorems && lake build
```
