# Erdős Problem 1085: Planar ($d = 2$) and Lenz ($d \ge 4$) Unit-Distance Lower Bounds in Lean 4

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Categories:** `math.CO`, `math.MG`
- **MSC2020:** `52C10`, `05C35`, `11N05`, `68V20`
- **Repository:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-05-erdos-1085-lenz/`, commit `83fc8af8d93df772aee0929e43ec7c97ebaadecf`)
- **Lean 4.35.0 Modules:**
  - [`Erdos1085Lenz.lean`](Erdos1085Lenz.lean) (8 public declarations: 7 theorems, 1 lemma; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)
  - [`Erdos1085LowerD2.lean`](Erdos1085LowerD2.lean) (48 public declarations: 8 theorems, 40 helper lemmas; plus 22 private helper lemmas for 70 proven declarations total; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)
- **Pinned Build Files:** [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.35.0`), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json) (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), [`LEAN_AXIOMS.txt`](LEAN_AXIOMS.txt)

## Main Theorem Statements

Let $f_d(n)$ denote the maximum number of unordered pairs at Euclidean distance $1$ among $n$ points in $\mathbb{R}^d$, defined locally in `Erdos1085Lenz.lean` and `Erdos1085LowerD2.lean` to match `unitDistNum` and `f` in `FormalConjectures/ErdosProblems/1085.lean` (without importing `FormalConjecturesUtil`).

### Planar Lower Bound ($d = 2$, `Erdos1085LowerD2.lean`)

1. **Erdős (1946) Planar Lower Bound:**
   $$\exists c > 0,\ \forall^\infty n,\quad n^{1 + c / \log\log n} < f_2(n)$$
   matching `Erdos1085.erdos_1085.variants.lower_d2`. (Note: Erdős's 1946 conjectured upper bound $f_2(n) \le n^{1 + O(1/\log\log n)}$, Problem #90, was disproved in May 2026 via algebraic number-theoretic constructions giving $f_2(n) \ge n^{1+c}$ for infinitely many $n$; see Sawin `arXiv:2605.20579` and Alon et al. `arXiv:2605.20695`.)

2. **Self-Contained Gaussian-Integer and Analytic Number Theory Pipeline:**
   - **Finite-Prime-Product Scaled-Lattice Engine (`erdos_1085_finite_prime_product`, `scaled_lattice_lower_bound`, `representations_of_prod_primes_mod_four_eq_one`):** For any finite set $S$ of primes $p \equiv 1 \pmod 4$ with $M = \prod_{p \in S} p$ and every $n \ge 64 M$,
     $$\frac{n}{8} \cdot 2^{|S|} \le f_2(n).$$
   - **Elementary Gauss Circle Estimate (`gaussBall_card_error`):** $\bigl||B(N)| - \pi N\bigr| \le 32 \sqrt{N}$ ($N \ge 1$) via Lebesgue measure on $\mathbb{C}$.
   - **Mertens and Chebyshev Estimates for Primes $p \equiv 1 \pmod 4$ (`sum_log_normNat_gaussBall`, `mertens_primesMod1`, `primesMod1_card_lower_bound`):** Elementary Mertens sum (error $\le 500$) and Chebyshev-type lower bound $\pi(N; 4, 1) \ge c_1 N / \log N$, feeding directly into `erdos_1085.variants.lower_d2`.

### Higher-Dimensional Lenz Lower Bounds ($d \ge 4$, `Erdos1085Lenz.lean`)

3. **General Lenz Lower Bound ($d \ge 4$):** For every integer $d \ge 4$ and $p = \lfloor d / 2 \rfloor$, distributing $n$ points as evenly as possible across $p$ mutually orthogonal circles of radius $1/\sqrt{2}$ yields the explicit Turán-sharp bound
   $$f_d(n) \ge \frac{p - 1}{2p} n^2 - \frac{p}{8}$$
   for all $n \in \mathbb{N}$ (`erdos_1085_lower_d4_lenz_explicit`), and in particular the existential statement `Erdos1085.erdos_1085.variants.lower_d4_lenz`.

4. **Exact $8 \mid n$ Inscribed-Square Bound in $\mathbb{R}^4$:** Placing $m$ rotated inscribed unit squares on each of two orthogonal circles of radius $1/\sqrt{2}$ in $\mathbb{R}^4$ (`sqConfig m`, cardinality $8m$) gives
   $$f_4(n) \ge \frac{n^2}{4} + n \qquad (8 \mid n)$$
   proved in both $\mathbb{N}$ (`erdos_1085_d4_eight_div`) and $\mathbb{R}$ (`erdos_1085_d4_eight_div_real`).

5. **Exact 16-Cell Count ($n = 8$ in $\mathbb{R}^4$):** At $m = 1$, the 8-vertex 16-cell (4-dimensional orthoplex) realizes the exact unit-distance count `unitDistNum (sqConfig 1) = 24` (`unitDistNum_16cell_exact`), giving $f_4(8) \ge 24$ (`erdos_1085_d4_16cell`).

## Literature Status & Concurrent Formalizations

- **$d = 2$:** Erdős (1946) lower bound; Spencer–Szemerédi–Trotter (1984) $O(n^{4/3})$ upper bound; May 2026 disproof of Erdős #90 (`arXiv:2605.20579`, `arXiv:2605.20695`).
- **$d = 3$:** Erdős (1960) disproved $f_3(n) \ll n^{4/3}$ by proving $f_3(n) = \Omega(n^{4/3}\log\log n)$; best upper bound is Zahl (2019), $O(n^{295/197+\varepsilon})$.
- **Even $d \ge 4$:** Completely settled by Erdős (1960, 1967), Brass (1997) (exact for $d = 4$, extended to $n \ge 5$ by van Wamelen 1999), and Swanepoel (2009) (exact for even $d \ge 6$, large $n$); see also van Kreveld (1992).
- **Odd $d \ge 5$:** Erdős–Pach (1990) proved $\frac{p-1}{2p}n^2 + \Theta(n^{4/3})$.
- **Concurrent Lean 4 formalizations (`google-deepmind/formal-conjectures`):** merged PR #8599 (`upper_d4_erdos`, `PALOMAR-2026-11-28-000059`), open PR #8347 (concurrent `lower_d4_lenz`), open PR #8123 (`lower_d2` drift note).

## Lean 4.35.0 Verification and Axiom Audit

```bash
lake build
```

All 8/8 public declarations in `Erdos1085Lenz.lean` and all 48/48 public declarations in `Erdos1085LowerD2.lean` depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`, with `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom axioms. See [`LEAN_AXIOMS.txt`](LEAN_AXIOMS.txt) for the complete 56-declaration `#print axioms` transcript.
