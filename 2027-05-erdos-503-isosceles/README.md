# Erdős Problem 503: Isosceles Sets in Euclidean Space in Lean 4.33.1

- **Author:** Drew Garman (BeaconLight Research)
- **arXiv Categories:** `math.MG`, `math.CO`
- **MSC2020:** `52C10`, `52C17`, `68V20`
- **Lean 4.33.1 Module:** [`Erdos503Isosceles.lean`](Erdos503Isosceles.lean) (58 public declarations: 15 theorems, 43 helper lemmas; 1,218 LOC; `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms)

## Main Theorem Statements

Let `Set.IsIsosceles A` denote that $A \subseteq \mathbb{R}^n$ is nonempty and every three distinct points of $A$ form an isosceles triangle, matching the exact definitions in `FormalConjectures/ErdosProblems/503.lean` and `FormalConjecturesForMathlib/Geometry/2d.lean`. Let
$$\operatorname{iso}(n) = \sup \{ |A| : A \subseteq \mathbb{R}^n,\ A \text{ is isosceles} \}.$$

1. **Uniform Finiteness and Boundedness (`isosceles_ncard_le`, `isosceles_bddAbove`):** Every isosceles set $A \subseteq \mathbb{R}^n$ satisfies $|A| \le 2\big((n+1)^2 + 1\big)^{n+1}$, proving `BddAbove` for the supremum in $\mathbb{N}$ via an elementary affine-basis and distance-pattern fiber argument.

2. **General Dimension Lower Bounds (`erdos_503.variants.lower_bound`, `erdos_503.variants.lower_bound_plus_one`):**
   - Exact signature match to `FormalConjectures/ErdosProblems/503.lean`:
     $$\binom{n+1}{2} \le \operatorname{iso}(n) \qquad (\forall n \in \mathbb{N})$$
     via the edge midpoints of a regular $n$-simplex (`simplex_midpoints_isosceles`).
   - Tighter general bound for all $n \in \mathbb{N}$:
     $$\binom{n+1}{2} + 1 \le \operatorname{iso}(n)$$
     by adjoining the circumcenter/centroid of the simplex edge midpoints (`simplex_midpoints_plus_centroid_isosceles`).

3. **Exact Sharp Lower Bound in $\mathbb{R}^6$ (`erdos_503.variants.R6_lower`, `exists_isosceles_R6_28`):**
   $$28 \le \operatorname{iso}(6)$$
   realized by the 27 vertices of the Schläfli polytope $2_{21}$ (a spherical 2-distance set with squared distances $\{2, 4\}$ on a sphere of squared radius $4/3$) together with its circumcenter in the 6-dimensional hyperplane $\sum_{k<6} x_k = 2$ of $\mathbb{R}^7$, matching Blokhuis's upper bound $\binom{8}{2} = 28$.

4. **Exact Sharp Lower Bound in $\mathbb{R}^8$ (`erdos_503.variants.R8_lower`, `exists_isosceles_R8_45`):**
   $$45 \le \operatorname{iso}(8)$$
   realized by Lisoněk's purely rational 45-point 2-distance set ($36 + 9$ points with squared distances $\{2, 4\}$) in the 8-dimensional hyperplane $\sum_{k<9} x_k = 2$ of $\mathbb{R}^9$, matching Blokhuis's upper bound $\binom{10}{2} = 45$.

## Prior Context

- A. Blokhuis (1984), *A new upper bound for the cardinality of 2-distance sets in Euclidean space*, proving $\operatorname{iso}(n) \le \binom{n+2}{2}$; P. Lisoněk (1997), *New maximal two-distance sets*, J. Combin. Theory Ser. A 77, 318–338 (exact 45-point construction in $\mathbb{R}^8$); Schläfli polytope $2_{21}$ ($27+1=28$ points in $\mathbb{R}^6$); `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/503.lean`).

## Scope (Unconditional vs. Open)

- **Unconditional:** All 15 theorems and 43 helper lemmas in `Erdos503Isosceles.lean` are completely unconditional and kernel-checked in Lean 4.33.1 with Mathlib, including `isosceles_bddAbove`, `erdos_503.variants.lower_bound`, `erdos_503.variants.lower_bound_plus_one`, `erdos_503.variants.R6_lower` ($28$), and `erdos_503.variants.R8_lower` ($45$).
- **Open:** Determining the exact value of $\operatorname{iso}(n)$ in general dimensions $n \ge 9$ (and formalizing Blokhuis's general $\binom{n+2}{2}$ upper bound in Lean 4) remains separate.

## Lean 4.33.1 Verification and Axiom Receipt

From any Lean 4.33.1 project with `Mathlib` configured:

```bash
lake env lean Erdos503Isosceles.lean
```

All 58 public declarations depend exclusively on a subset of the three standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0 sorry`, `0 admit`, `0 native_decide`, and `0` custom axioms. Key verified theorems (15):
- `isosceles_ncard_le`, `isosceles_bddAbove`
- `simplex_midpoints_isosceles`, `simplex_midpoints_plus_centroid_isosceles`
- `erdos_503.variants.lower_bound_plus_one`, `erdos_503.variants.lower_bound`
- `lisonek45_card`, `lisonek45_two_dist_sq`, `exists_isosceles_R8_45`, `erdos_503.variants.R8_lower`
- `schlafli27_card`, `schlafli27_two_dist_sq`, `schlafli27_spherical`, `exists_isosceles_R6_28`, `erdos_503.variants.R6_lower`
