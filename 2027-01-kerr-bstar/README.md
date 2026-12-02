# A Lean 4-Certified Sharp Uniform Enclosure of the Spin-2 Kerr Teukolsky–Starobinsky Constant

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `gr-qc` (primary), `math.AP` (cross-list)
- **MSC2020:** `83C57` (primary), `34L15`, `68V20` (secondary)
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)

## Main Theorem Statement

Let $\mathcal{C}_2(M, a, \omega, \ell, m)$ denote the radial spin-2 Teukolsky–Starobinsky constant for regular spin-weighted spheroidal eigenmodes on a subextremal Kerr spacetime ($M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $m, \ell \in \mathbb{Z}$, $\ell \ge \max(2, |m|)$) in the normalization of Casals and Teixeira da Costa (2021). Over the entire unbounded parameter and mode domain, the uniform infimum $b_* := \inf \mathcal{C}_2$ satisfies the strict rational enclosure
$$\frac{1505725059}{10^7} < b_* < \frac{1505725061}{10^7} \qquad (150.5725059 < b_* < 150.5725061),$$
an interval of width $2 \times 10^{-7}$. Moreover, every regular mode with $c = a\omega \ge 0$ attaining the extremal lower-envelope threshold $F(c, m, L) := B(c, m, L) + 144c^2 \le 1505725061/10^7$ lies in the critical sector $(\ell, m) = (2, 2)$.

## Prior Record

- M. Casals and R. Teixeira da Costa, *Hidden spectral symmetries and mode stability of subextremal Kerr(-dS) black holes*, Commun. Math. Phys. **394** (2022), 797–832 (arXiv:2105.13329), which established qualitative positivity $b_* > 0$.

## Scope (Unconditional vs. Conditional)

- **Unconditional** across the entire unbounded subextremal Kerr parameter and mode domain ($M > 0$, $|a| < M$, $\omega \in \mathbb{R}$, $\ell \ge \max(2, |m|)$).

## Lean 4.33.1 Verification

The companion Lean 4.33.1 modules certifying the polynomial envelopes, eigenvalue bounds, and global elimination are archived in [`BeaconLight-Research/general-relativity-black-hole-theorems`](https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems):

```bash
git clone https://github.com/BeaconLight-Research/general-relativity-black-hole-theorems.git
cd general-relativity-black-hole-theorems && lake build
```
