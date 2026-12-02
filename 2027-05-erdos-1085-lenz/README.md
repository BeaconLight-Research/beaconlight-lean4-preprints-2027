# Erdős Problem 1085: Planar ($d = 2$) and Lenz ($d \ge 4$) Unit-Distance Lower Bounds in Lean 4.33.1

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.CO`, `math.MG`
- **MSC2020:** `52C10`, `05C35`, `11N05`, `68V20`
- **Lean 4.33.1 Modules:**
  - [`Erdos1085Lenz.lean`](Erdos1085Lenz.lean) (8 public declarations: 7 theorems, 1 lemma; 802 LOC; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)
  - [`Erdos1085LowerD2.lean`](Erdos1085LowerD2.lean) (48 public declarations: 8 theorems, 40 helper lemmas; plus 22 private helper lemmas for 70 proven declarations total; 2,283 LOC; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)

## Main Theorem Statements

Let $f_d(n)$ denote the maximum number of unordered pairs at Euclidean distance $1$ among $n$ points in $\mathbb{R}^d$, defined in exact agreement with `FormalConjectures/ErdosProblems/1085.lean` (`unitDistNum` and `f`).

### Planar Lower Bound ($d = 2$, `Erdos1085LowerD2.lean`)

1. **Erdős (1946) Planar Lower Bound:**
   $$\exists c > 0,\ \forall^\infty n,\quad n^{1 + c / \log\log n} < f_2(n)$$
   matching the exact signature and definitions of `Erdos1085.erdos_1085.variants.lower_d2` in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1085.lean`).

2. **Self-Contained Gaussian-Integer and Analytic Number Theory Pipeline:**
   - **Finite-Prime-Product Scaled-Lattice Engine (`erdos_1085_finite_prime_product`, `scaled_lattice_lower_bound`, `representations_of_prod_primes_mod_four_eq_one`):** For any finite set $S$ of primes $p \equiv 1 \pmod 4$ with $M = \prod_{p \in S} p$ and every $n \ge 64 M$,
     $$\frac{n}{8} \cdot 2^{|S|} \le f_2(n).$$
   - **Elementary Gauss Circle Estimate (`gaussBall_card_error`):** $|B(N) - \pi N| \le 17 \sqrt{N}$ via Lebesgue measure on $\mathbb{C}$.
   - **Mertens and Chebyshev Estimates for Primes $p \equiv 1 \pmod 4$ (`sum_log_normNat_gaussBall`, `mertens_primesMod1`, `primesMod1_card_lower_bound`):** Elementary Mertens sum and Chebyshev-type lower bound $\pi(x; 4, 1) \ge c_1 x / \log x$, feeding directly into `erdos_1085.variants.lower_d2`.

### Higher-Dimensional Lenz Lower Bounds ($d \ge 4$, `Erdos1085Lenz.lean`)

3. **General Lenz Lower Bound ($d \ge 4$):** For every integer $d \ge 4$ and $p = \lfloor d / 2 \rfloor$, distributing $n$ points as evenly as possible across $p$ mutually orthogonal circles of radius $1/\sqrt{2}$ yields the explicit Turán-sharp bound
   $$f_d(n) \ge \frac{p - 1}{2p} n^2 - \frac{p}{8}$$
   for all $n \in \mathbb{N}$ (`erdos_1085_lower_d4_lenz_explicit`), and in particular the existential statement
   $$\exists C \in \mathbb{R},\ \forall n \in \mathbb{N},\quad \frac{\lfloor d/2 \rfloor - 1}{2\lfloor d/2 \rfloor} n^2 - C \le f_d(n)$$
   matching the exact signature of `Erdos1085.erdos_1085.variants.lower_d4_lenz` in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1085.lean`).

4. **Exact $8 \mid n$ Inscribed-Square Bound in $\mathbb{R}^4$:** Placing $m$ rotated inscribed unit squares on each of two orthogonal circles of radius $1/\sqrt{2}$ in $\mathbb{R}^4$ (`sqConfig m`, cardinality $8m$) gives
   $$f_4(n) \ge \frac{n^2}{4} + n \qquad (8 \mid n)$$
   proved in both $\mathbb{N}$ (`erdos_1085_d4_eight_div`) and $\mathbb{R}$ (`erdos_1085_d4_eight_div_real`).

5. **Exact 16-Cell Count ($n = 8$ in $\mathbb{R}^4$):** At $m = 1$, the 8-vertex 16-cell (4-dimensional orthoplex) realizes the exact unit-distance count `unitDistNum (sqConfig 1) = 24` (`unitDistNum_16cell_exact`), giving $f_4(8) \ge 24$ (`erdos_1085_d4_16cell`).

## Prior Context

- P. Erdős (1946), *On sets of distances of $n$ points*, Amer. Math. Monthly 53 (1946), 248–250; H. Lenz (1955), orthogonal-circle unit-distance construction in $\mathbb{R}^d$ ($d \ge 4$); P. Erdős (1960), *On sets of distances of $n$ points in Euclidean space*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 5 (1960), 165–169; `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1085.lean`).

## Scope (Unconditional vs. Open)

- **Unconditional:** All 8 public declarations in `Erdos1085Lenz.lean` and all 48 public declarations (plus 22 private helper lemmas) in `Erdos1085LowerD2.lean` are completely unconditional and kernel-checked in Lean 4.33.1 with Mathlib.
- **Open:** Upper bounds matching the conjectured planar growth $f_2(n) \le n^{1 + O(1/\log\log n)}$, the 3-dimensional bound $f_3(n) \ll n^{4/3}$, and sharp higher-order asymptotics for $f_d(n)$ remain open.

## Lean 4.33.1 Verification and Axiom Receipt

From any Lean 4.33.1 project with `Mathlib` configured:

```bash
lake env lean Erdos1085Lenz.lean
lake env lean Erdos1085LowerD2.lean
```

All exported theorems depend exclusively on a subset of the three standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom axioms. Key exported theorems:
- `Erdos1085.erdos_1085.variants.lower_d2` (`Erdos1085LowerD2.lean`)
- `Erdos1085.erdos_1085_finite_prime_product`, `Erdos1085.scaled_lattice_lower_bound`, `Erdos1085.gaussBall_card_error`, `Erdos1085.mertens_primesMod1`, `Erdos1085.primesMod1_card_lower_bound` (`Erdos1085LowerD2.lean`)
- `Erdos1085.erdos_1085.variants.lower_d4_lenz`, `Erdos1085.erdos_1085_lower_d4_lenz_explicit` (`Erdos1085Lenz.lean`)
- `Erdos1085.erdos_1085_d4_eight_div`, `Erdos1085.erdos_1085_d4_eight_div_real`, `Erdos1085.unitDistNum_16cell_exact`, `Erdos1085.erdos_1085_d4_16cell` (`Erdos1085Lenz.lean`)
