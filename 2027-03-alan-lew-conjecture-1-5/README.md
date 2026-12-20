# Partial Sums of Upper Laplacian Eigenvalues in Simplicial Complexes

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ · `dru@drewgarman.dev`)
- **Date / Version:** December 2026 (v2.1)
- **Canonical Preprint Archive:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-03-alan-lew-conjecture-1-5/`)
- **arXiv Category:** `math.CO`
- **MSC2020:** `05C50`, `05E45`
- **Manuscript:** [`main.pdf`](main.pdf) · [`main.tex`](main.tex)
- **Lean 4.33.1 Module:** [`AlanLewConj15.lean`](AlanLewConj15.lean) (pinned via [`lean-toolchain`](lean-toolchain) to `leanprover/lean4:v4.33.1`; 14 theorems; `Std`-only, zero Mathlib; `0 sorry`, `0 native_decide`, `#print axioms` audited on 14/14 theorems, standard axioms only; SHA-256 `c6830c600d83926200842c876acb454e3fbaf496344dd194dc89a4d8b0577c21`)

## Main Theorem Statements

1. **Universal integer face cutoff (Theorem 1):** In every dimension $r \ge 1$, Alan Lew's Conjecture 1.5 inequality holds for $k \ge 2$ whenever the number of $r$-faces satisfies
   $$m \le N(k) := k + \left\lfloor \frac{k\sqrt{k-1}}{2} \right\rfloor,$$
   and recovers Lew's unconditional $k = 1$ bound (Proposition 7.4 of Lew 2025).
2. **Abstract sharpness at index five (Theorem 2):** At index $k = 5$ and $m = N(5) = 10$, equality in the universal signed-matrix relaxation occurs for a symmetric conference matrix; for every $m \ge 11$, some signed complete graph of order $m$ violates the abstract signed-matrix inequality at index $k = 5$.
3. **Simplicial non-realizability (Proposition 1):** Every complete ridge-adjacency family of $r$-faces is a clique in a Johnson graph $J(v, r+1)$ and hence has signed adjacency matrix switching-equivalent to $\pm(J - I)$. No simplicial boundary realizes the conference matrix of Theorem 2, and every complete ridge-adjacency family satisfies Conjecture 1.5 for all admissible $k$.
4. **Bounded ridge-degree criterion (Corollary 1):** For maximum ridge degree $\Delta$, Conjecture 1.5 holds for all family sizes whenever $(r+1)(\Delta - 1) \le 2(k - 1)$.

## Prior Record

- A. Lew (2025), *Sums of Laplacian eigenvalues and sums of degrees*, `arXiv:2508.04209` (Conjecture 1.5; Proposition 7.3 on extremal lifting; Proposition 7.4 on $k = 1$).
- R. Abebe and J. Pfeffer (2012), *On the partial sum of the Laplacian eigenvalues of abstract simplicial complexes*; R. Abebe (2019), *A conjectural Brouwer inequality for higher-dimensional Laplacian spectra*, `arXiv:1907.07541`.
- P. K. Kothari and S. Tudose (2026), *On Brouwer's Laplacian conjecture*, `arXiv:2606.12197` (complete resolution of the graph case $r = 1$ for all simple graphs and all $1 \le k \le n$).

## Scope (Unconditional vs. Conditional / External)

- **Unconditional (proved in `main.tex`):** The integer face cutoff $m \le N(k)$ (Theorem 1), abstract signed-matrix sharpness at index $k = 5, m = 10$ and $m \ge 11$ violation (Theorem 2), Johnson-graph simplicial non-realizability of complete ridge-adjacency conference signings (Proposition 1), the bounded ridge-degree criterion (Corollary 1), the self-contained vertex-count moment bound (Proposition 2) and $k \ge R = \binom{v-1}{r}$ reduction, and the apex-last coning identity $B_{\mathrm{cone}}^\top B_{\mathrm{cone}} = B^\top B + I_m$.
- **Lean 4.33.1 scope (`AlanLewConj15.lean`):** Formalizes the **$k = 5$ instance** of Theorem 1 (`ten_faces`, giving $N(5) = 10$ and $11 > N(5)$) and the $k = 5$ finite $10 \times 10$ conference-matrix and extension-barrier checks of Theorem 2 (`conference`, `conf_symm`, `conf_offdiag_unit`, `trace_and_row`, `equality_five`, `extension_barrier`), the general $(r, \Delta, k, x, b)$ scalar arithmetic of Corollary 1 (`ridge_charge`, `ridge_square`, `theoremC`), and the conditional ledger-start ratio `cutoff_bound` ($K \le \texttt{certifiedStart}(r+1) \implies 7K \le 12(r+1)$). The general-$k$ analytical proof of Theorem 1, spectral interpretations, Johnson-graph realizability (Proposition 1), and the vertex-count moment bound (Proposition 2) are proved in `main.tex`.
- **External companion archive (`BeaconLight-Research/alan-lew-conjecture-1-5`, rev. `375e313d94c7`):** Contains separate Lean reductions ($k=1,2$), finite computational sweeps, and pending audit items (such as $r=5$ count-cell sweeps and $12/7$ spectral coverage) whose inputs are external to this manuscript and not claimed as self-contained theorems here.
- **Open:** Full resolution of Lew's Conjecture 1.5 for general simplicial complexes with $m > N(k)$ remains open.

## Lean 4.33.1 Verification

`AlanLewConj15.lean` imports `Std` only (no `Mathlib` required) and compiles directly under Lean 4.33.1:

```bash
lean AlanLewConj15.lean
```

Verified theorems (14): `finite_ratios`, `uniform_ratio`, `cutoff_bound`, `maximal_row`, `ten_faces`, `conference`, `conf_symm`, `conf_offdiag_unit`, `trace_and_row`, `equality_five`, `extension_barrier`, `ridge_charge`, `ridge_square`, `theoremC`.
