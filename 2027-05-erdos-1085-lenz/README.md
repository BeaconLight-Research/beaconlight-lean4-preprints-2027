# Erdős Problem 1085: Lenz Orthogonal-Circle Lower Bounds in Lean 4.33.1

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.CO`, `math.MG`
- **MSC2020:** `52C10`, `05C35`, `68V20`
- **Lean 4.33.1 Module:** [`Erdos1085Lenz.lean`](Erdos1085Lenz.lean) (8 public declarations: 7 theorems, 1 lemma; 802 LOC; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)

## Main Theorem Statements

Let $f_d(n)$ denote the maximum number of unordered pairs at Euclidean distance $1$ among $n$ points in $\mathbb{R}^d$, defined in exact agreement with `FormalConjectures/ErdosProblems/1085.lean` (`unitDistNum` and `f`).

1. **General Lenz Lower Bound ($d \ge 4$):** For every integer $d \ge 4$ and $p = \lfloor d / 2 \rfloor$, distributing $n$ points as evenly as possible across $p$ mutually orthogonal circles of radius $1/\sqrt{2}$ yields the explicit Turán-sharp bound
   $$f_d(n) \ge \frac{p - 1}{2p} n^2 - \frac{p}{8}$$
   for all $n \in \mathbb{N}$ (`erdos_1085_lower_d4_lenz_explicit`), and in particular the existential statement
   $$\exists C \in \mathbb{R},\ \forall n \in \mathbb{N},\quad \frac{\lfloor d/2 \rfloor - 1}{2\lfloor d/2 \rfloor} n^2 - C \le f_d(n)$$
   matching the exact signature of `Erdos1085.erdos_1085.variants.lower_d4_lenz` in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1085.lean`).

2. **Exact $8 \mid n$ Inscribed-Square Bound in $\mathbb{R}^4$:** Placing $m$ rotated inscribed unit squares on each of two orthogonal circles of radius $1/\sqrt{2}$ in $\mathbb{R}^4$ (`sqConfig m`, cardinality $8m$) gives
   $$f_4(n) \ge \frac{n^2}{4} + n \qquad (8 \mid n)$$
   proved in both $\mathbb{N}$ (`erdos_1085_d4_eight_div`) and $\mathbb{R}$ (`erdos_1085_d4_eight_div_real`).

3. **Exact 16-Cell Count ($n = 8$ in $\mathbb{R}^4$):** At $m = 1$, the 8-vertex 16-cell (4-dimensional orthoplex) realizes the exact unit-distance count `unitDistNum (sqConfig 1) = 24` (`unitDistNum_16cell_exact`), giving $f_4(8) \ge 24$ (`erdos_1085_d4_16cell`).

## Prior Context

- H. Lenz (1955), orthogonal-circle unit-distance construction in $\mathbb{R}^d$ ($d \ge 4$); P. Erdős (1960), *On sets of distances of $n$ points in Euclidean space*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 5 (1960), 165–169; `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1085.lean`).

## Scope (Unconditional vs. Open)

- **Unconditional:** All seven theorems and one public lemma in `Erdos1085Lenz.lean` are completely unconditional and kernel-checked in Lean 4.33.1 with Mathlib.
- **Open:** Sharp higher-order asymptotics for $f_d(n)$ (and in particular the conjectured planar bound $f_2(n) \le n^{1 + O(1/\log\log n)}$ and 3-dimensional bound $f_3(n) \ll n^{4/3}$) remain open.

## Lean 4.33.1 Verification and Axiom Receipt

From any Lean 4.33.1 project with `Mathlib` configured:

```bash
lake env lean Erdos1085Lenz.lean
```

All exported theorems depend exclusively on a subset of the three standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom axioms. The module includes `#print axioms` checks for:
- `Erdos1085.erdos_1085.variants.lower_d4_lenz`
- `Erdos1085.erdos_1085_lower_d4_lenz_explicit`
- `Erdos1085.erdos_1085_d4_eight_div`
- `Erdos1085.erdos_1085_d4_eight_div_real`
- `Erdos1085.unitDistNum_16cell_exact`
- `Erdos1085.erdos_1085_d4_16cell`

Additional public declarations: `card_sqConfig`, `unitDistNum_sqConfig_ge`.
