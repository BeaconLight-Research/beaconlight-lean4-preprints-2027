# Erdős Problem 503: Isosceles Sets in Euclidean Space in Lean 4

- **Author:** Drew Garman (BeaconLight Research, Phoenix, AZ — `dru@drewgarman.dev`)
- **Date:** December 2026
- **arXiv Categories:** `math.MG`, `math.CO`
- **MSC2020:** `52C10`, `52C17`, `68V20`
- **Repository:** `https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027` (`2027-05-erdos-503-isosceles/`)
- **Lean 4 Module:** [`Erdos503Isosceles.lean`](Erdos503Isosceles.lean) (65 public theorems & lemmas: 22 theorems, 43 helper lemmas; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, zero warnings)
- **Pinned Build Files:** [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`LEAN_AXIOMS.txt`](LEAN_AXIOMS.txt)

## Main Theorem Statements

Let `Erdos503.Set.IsIsosceles A` denote our self-contained local definition that $A \subseteq \mathbb{R}^n$ is nonempty and every three distinct points of $A$ form an isosceles triangle. Let
$$\operatorname{iso}(n) = \sup \{ A.\mathrm{ncard} : A \subseteq \mathbb{R}^n,\ A \text{ is isosceles} \}.$$

1. **Uniform Finiteness and Boundedness (`isosceles_ncard_le`, `isosceles_bddAbove`):** Every isosceles set $A \subseteq \mathbb{R}^n$ satisfies $A.\mathrm{Finite} \wedge |A| \le 2\big((n+1)^2 + 1\big)^{n+1}$, proving both finiteness and `BddAbove` for the supremum in $\mathbb{N}$ via an elementary affine-basis and distance-pattern fiber argument (`φ : ℝ^n → (B₀ → Option D)`).

2. **Blokhuis Universal Polynomial-Method Upper Bound (`two_dist_card_le`, `spherical_two_dist_card_le`, `blokhuis_upper_bound`, `erdos_503.variants.blokhuis_upper`):**
   $$\operatorname{iso}(n) \le \binom{n+2}{2} \qquad (\forall n \in \mathbb{N})$$
   proved unconditionally via Gallai's rainbow-free orthogonal decomposition combined with linear-independence dimension bounds on polynomial evaluations over $\mathbb{R}^n$.

3. **General Dimension Lower Bounds (`erdos_503.variants.lower_bound_exists`, `erdos_503.variants.lower_bound`, `erdos_503.variants.lower_bound_plus_one`):**
   - Tighter general bound for all $n \in \mathbb{N}$:
     $$\binom{n+1}{2} + 1 \le \operatorname{iso}(n)$$
     via Alweiss's regular $n$-simplex edge-midpoint construction together with its circumcenter/centroid (`simplex_midpoints_plus_centroid_isosceles`).
   - Implies both the pre-PR-#6951 `sSup` lower bound $\binom{n+1}{2} \le \operatorname{iso}(n)$ (`erdos_503.variants.lower_bound`) and the post-PR-#6951 existential form $\exists m \in \{A.\mathrm{ncard} : A \text{ isosceles}\},\ \binom{n+1}{2} \le m$ (`erdos_503.variants.lower_bound_exists`).

4. **Closed Exact Value in $\mathbb{R}^6$ (`erdos_503.variants.R6_exact`, `erdos_503.variants.R6_lower`, `exists_isosceles_R6_28`):**
   $$\operatorname{iso}(6) = 28$$
   combining the 27 vertices of the Schläfli polytope $2_{21}$ (a spherical 2-distance set with squared distances $\{2, 4\}$ on a sphere of squared radius $4/3$) plus its circumcenter in the 6-dimensional hyperplane $\sum_{k<6} x_k = 2$ of $\mathbb{R}^7$ with Blokhuis's upper bound $\binom{8}{2} = 28$.

5. **Closed Exact Value in $\mathbb{R}^8$ (`erdos_503.variants.R8_exact`, `erdos_503.variants.R8_lower`, `exists_isosceles_R8_45`):**
   $$\operatorname{iso}(8) = 45$$
   combining Lisoněk's purely rational 45-point 2-distance set ($36 + 9$ points with squared distances $\{2, 4\}$) in the 8-dimensional hyperplane $\sum_{k<9} x_k = 2$ of $\mathbb{R}^9$ with Blokhuis's upper bound $\binom{10}{2} = 45$.

## Relation to Upstream `google-deepmind/formal-conjectures` & Prior Formalizations

- `Erdos503Isosceles.lean` is self-contained (defining local copies of `Set.IsIsosceles` and `ℝ^n` rather than importing `FormalConjecturesUtil`).
- Upstream `google-deepmind/formal-conjectures` merged PR #6951 on 2026-11-01 removing `sSup` from `erdos_503.variants.lower_bound` in favor of an existential statement; we prove both forms.
- Upstream `google-deepmind/formal-conjectures` merged PR #8629 on 2026-12-01 linking Lean 4 formalizations of Kelly's $\mathbb{R}^2$ bound (`PALOMAR-2026-11-29-000014`), Croft's $\mathbb{R}^3$ bound (`PALOMAR-2026-11-29-000015`), and Blokhuis's general $\binom{n+2}{2}$ polynomial-method upper bound (`PALOMAR-2026-11-29-000047`, `yooeonwoo/erdos-503-blokhuis-lean`).

## Prior Context

- L. M. Kelly (1947), *Amer. Math. Monthly* 54, 227–229 ($\operatorname{iso}(2) = 6$); H. T. Croft (1962), *Proc. London Math. Soc.* (3) 12, 400–424 ($\operatorname{iso}(3) = 8$); A. Blokhuis (1984), *A new upper bound for the cardinality of 2-distance sets in Euclidean space*, Annals of Discrete Mathematics 20 (North-Holland Math. Stud. 87), pp. 65–66; A. Blokhuis (1984), *Few-Distance Sets*, CWI Tract 7, CWI, Amsterdam; P. Lisoněk (1997), *New maximal two-distance sets*, J. Combin. Theory Ser. A 77, 318–338; Y. J. Ionin (2009), *Isosceles sets*, Electron. J. Combin. 16, #R141 (exact values for $n \le 7$; with Lisoněk and Blokhuis, $n \le 8$).

## Lean 4 Verification and Axiom Audit

```bash
lake build
```

All 65/65 public theorems and lemmas in `Erdos503Isosceles.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms). See [`LEAN_AXIOMS.txt`](LEAN_AXIOMS.txt) for the complete 65-declaration `#print axioms` output.
