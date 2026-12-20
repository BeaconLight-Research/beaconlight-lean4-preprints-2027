/-
Erdős Problem 503: Isosceles Sets in Euclidean Space
Kernel-verified in Lean 4 with Mathlib (complete proofs, kernel-checked, standard axioms only).

Self-contained formalization defining local copies of `Set.IsIsosceles` and `ℝ^n` (without importing
`FormalConjecturesUtil`). Note: upstream `google-deepmind/formal-conjectures` removed `sSup` from
`erdos_503.variants.lower_bound` on 2026-11-01 (PR #6951) in favor of an existential statement;
this module proves both the existential witnesses (`simplex_midpoints_isosceles`,
`simplex_midpoints_plus_centroid_isosceles`, `exists_isosceles_R6_28`, `exists_isosceles_R8_45`),
the general `sSup` lower bounds, Blokhuis's 1984 universal polynomial-method upper bound
`iso(n) ≤ C(n + 2, 2)` (`blokhuis_upper_bound`, `erdos_503.variants.blokhuis_upper`), and the
resulting closed exact equalities in `ℝ^6` and `ℝ^8`:
- General lower bounds: `C(n+1, 2)` and `C(n+1, 2) + 1` (Alweiss simplex edge midpoints + centroid)
- Blokhuis universal upper bound: `iso(n) ≤ C(n+2, 2)` for all `n : ℕ` (Gallai rainbow-free
    orthogonal decomposition + polynomial-method 2-distance bounds `two_dist_card_le` and
    `spherical_two_dist_card_le`)
- Closed exact value `iso(6) = 28` (`erdos_503.variants.R6_exact`: Schläfli `2_{21}` 27-point
    spherical 2-distance set + center matching Blokhuis's `C(8, 2) = 28`)
- Closed exact value `iso(8) = 45` (`erdos_503.variants.R8_exact`: Lisoněk's purely rational
    45-point 2-distance set in `ℚ^9` matching Blokhuis's `C(10, 2) = 45`)
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

namespace Erdos503

/-! ## Exact FormalConjectures Definitions -/

/-- Notation `ℝ^n` for `EuclideanSpace ℝ (Fin n)`, matching `FormalConjecturesForMathlib`. -/
scoped notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- The ternary relation `r` holds triplewise on `s` if `r x y z` for all distinct `x, y, z ∈ s`. -/
protected def Set.Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

/-- Three points form an isosceles triangle if at least two pairwise distances are equal. -/
def IsIsosceles {α : Type*} [Dist α] (p q r : α) : Prop :=
  dist p q = dist q r ∨ dist q r = dist r p ∨ dist r p = dist p q

/-- A set `A` is isosceles if it is nonempty and every three distinct points form an isosceles
triangle. Matches `Set.IsIsosceles` in `FormalConjecturesForMathlib/Geometry/2d.lean`. -/
nonrec def Set.IsIsosceles {α : Type} [Dist α] (A : Set α) : Prop :=
  Nonempty A ∧ Erdos503.Set.Triplewise A (IsIsosceles · · ·)

/-! ## General Helper Lemmas -/

/-- Distance equality is equivalent to squared-distance equality in a metric space. -/
lemma dist_eq_of_dist_sq_eq {α : Type*} [PseudoMetricSpace α] {x y u v : α}
    (h : dist x y ^ 2 = dist u v ^ 2) : dist x y = dist u v := by
  have h1 : 0 ≤ dist x y := dist_nonneg
  have h2 : 0 ≤ dist u v := dist_nonneg
  nlinarith

/-- If every pair of distinct points in `A` has squared distance in `{d₁, d₂}`, then `A` is
triplewise isosceles. -/
lemma triplewise_isIsosceles_of_two_dist_sq {α : Type*} [PseudoMetricSpace α]
    {A : Set α} {d₁ d₂ : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ^ 2 = d₁ ∨ dist x y ^ 2 = d₂) :
    Erdos503.Set.Triplewise A (IsIsosceles · · ·) := by
  intro x hx y hy z hz hxy hyz hxz
  have h1 := h x hx y hy hxy
  have h2 := h y hy z hz hyz
  have h3 := h z hz x hx hxz.symm
  unfold IsIsosceles
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))
  · exact Or.inr (Or.inr (dist_eq_of_dist_sq_eq (h3.trans h1.symm)))
  · exact Or.inr (Or.inl (dist_eq_of_dist_sq_eq (h2.trans h3.symm)))
  · exact Or.inr (Or.inl (dist_eq_of_dist_sq_eq (h2.trans h3.symm)))
  · exact Or.inr (Or.inr (dist_eq_of_dist_sq_eq (h3.trans h1.symm)))
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))
  · exact Or.inl (dist_eq_of_dist_sq_eq (h1.trans h2.symm))

/-- Adding a point `c` equidistant from all points of a triplewise-isosceles set `A` preserves the
triplewise-isosceles property. -/
lemma triplewise_isIsosceles_insert_center {α : Type*} [PseudoMetricSpace α]
    {A : Set α} {c : α} {r : ℝ}
    (hA : Erdos503.Set.Triplewise A (IsIsosceles · · ·))
    (hc : ∀ x ∈ A, dist x c ^ 2 = r) :
    Erdos503.Set.Triplewise (insert c A) (IsIsosceles · · ·) := by
  intro x hx y hy z hz hxy hyz hxz
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hz with rfl | hz
  · exact (hxy rfl).elim
  · exact (hxy rfl).elim
  · exact (hxz rfl).elim
  · unfold IsIsosceles
    right; right
    have h1 : dist z x ^ 2 = r := hc z hz
    have h2 : dist x y ^ 2 = r := by rw [dist_comm]; exact hc y hy
    exact dist_eq_of_dist_sq_eq (h1.trans h2.symm)
  · exact (hyz rfl).elim
  · unfold IsIsosceles
    left
    have h1 : dist x y ^ 2 = r := hc x hx
    have h2 : dist y z ^ 2 = r := by rw [dist_comm]; exact hc z hz
    exact dist_eq_of_dist_sq_eq (h1.trans h2.symm)
  · unfold IsIsosceles
    right; left
    have h1 : dist y z ^ 2 = r := hc y hy
    have h2 : dist z x ^ 2 = r := by rw [dist_comm]; exact hc x hx
    exact dist_eq_of_dist_sq_eq (h1.trans h2.symm)
  · exact hA hx hy hz hxy hyz hxz

/-- Squared Euclidean distance on `ℝ^m` expressed as a finite sum of squared coordinate differences. -/
lemma euclidean_dist_sq {m : ℕ} (x y : ℝ^m) :
    dist x y ^ 2 = ∑ k : Fin m, (x k - y k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  congr 1
  ext k
  rw [Real.dist_eq, sq_abs]

/-- Any affine hyperplane `{x ∈ ℝ^(n+1) | ⟪w, x⟫ = c}` orthogonal to a nonzero vector `w` embeds
isometrically into `ℝ^n`. -/
lemma exists_isometric_embedding_of_orthogonal_hyperplane
    (n : ℕ) (w : ℝ^(n + 1)) (hw : w ≠ 0) :
    ∃ f : ℝ^(n + 1) → ℝ^n,
      ∀ x y : ℝ^(n + 1), inner ℝ w x = inner ℝ w y → dist (f x) (f y) = dist x y := by
  let L : Submodule ℝ (ℝ^(n + 1)) := Submodule.span ℝ {w}
  let H : Submodule ℝ (ℝ^(n + 1)) := Lᗮ
  have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hw
  have hadd : Module.finrank ℝ L + Module.finrank ℝ H = n + 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_euclideanSpace_fin] at h1
    exact h1
  have hH : Module.finrank ℝ H = n := by omega
  let b : OrthonormalBasis (Fin n) ℝ H := (stdOrthonormalBasis ℝ H).reindex (finCongr hH)
  let Φ : H ≃ₗᵢ[ℝ] ℝ^n := b.repr
  let P : ℝ^(n + 1) →L[ℝ] H := H.orthogonalProjectionOnto
  refine ⟨fun x => Φ (P x), fun x y hxy => ?_⟩
  have hmem : x - y ∈ H := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, inner_sub_right]
    simp [hxy]
  rw [dist_eq_norm, dist_eq_norm, ← map_sub Φ, Φ.norm_map, ← map_sub P,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hmem⟩]
  rfl

/-- Transport an isosceles finite set lying in an orthogonal hyperplane of `ℝ^(n+1)` to `ℝ^n`. -/
lemma exists_isosceles_of_hyperplane_finset
    {n : ℕ} {w : ℝ^(n + 1)} (hw : w ≠ 0) {c : ℝ}
    (S : Finset (ℝ^(n + 1))) (hS_ne : S.Nonempty)
    (hS_hyp : ∀ x ∈ S, inner ℝ w x = c)
    (hS_iso : Erdos503.Set.Triplewise (S : Set (ℝ^(n + 1))) (IsIsosceles · · ·)) :
    ∃ A : Set (ℝ^n), Erdos503.Set.IsIsosceles A ∧ A.ncard = S.card := by
  obtain ⟨f, hf⟩ := exists_isometric_embedding_of_orthogonal_hyperplane n w hw
  refine ⟨f '' (S : Set (ℝ^(n + 1))), ?_, ?_⟩
  · constructor
    · obtain ⟨x, hx⟩ := hS_ne
      exact ⟨⟨f x, ⟨x, hx, rfl⟩⟩⟩
    · intro a ha b hb d hd hab hbd had
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      rcases hd with ⟨z, hz, rfl⟩
      have hxy : x ≠ y := fun h => hab (congrArg f h)
      have hyz : y ≠ z := fun h => hbd (congrArg f h)
      have hxz : x ≠ z := fun h => had (congrArg f h)
      have hiso := hS_iso hx hy hz hxy hyz hxz
      unfold IsIsosceles at hiso ⊢
      rw [hf x y ((hS_hyp x hx).trans (hS_hyp y hy).symm),
          hf y z ((hS_hyp y hy).trans (hS_hyp z hz).symm),
          hf z x ((hS_hyp z hz).trans (hS_hyp x hx).symm)]
      exact hiso
  · have hinj : Set.InjOn f (S : Set (ℝ^(n + 1))) := by
      intro x hx y hy hxy
      have hd : dist x y = 0 := by
        rw [← hf x y ((hS_hyp x hx).trans (hS_hyp y hy).symm), hxy, dist_self]
      exact dist_eq_zero.mp hd
    rw [hinj.ncard_image, Set.ncard_coe_finset]

/-! ## Boundedness of Isosceles Sets in `ℝ^n` (Enables `le_csSup`) -/

/-- If `dist y₁ b = dist y₂ b` and `dist y₁ b₀ = dist y₂ b₀`, then `y₁ - y₂ ⊥ b - b₀`. -/
lemma inner_sub_eq_zero_of_dist_eq {m : ℕ} {y₁ y₂ b b₀ : ℝ^m}
    (hb : dist y₁ b = dist y₂ b) (hb₀ : dist y₁ b₀ = dist y₂ b₀) :
    inner ℝ (y₁ - y₂) (b - b₀) = 0 := by
  have h1 : ‖y₁ - b‖ ^ 2 = ‖y₂ - b‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hb]
  have h2 : ‖y₁ - b₀‖ ^ 2 = ‖y₂ - b₀‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hb₀]
  rw [norm_sub_sq_real, norm_sub_sq_real] at h1 h2
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- If `dist y₁ b = dist y₁ b₀` and `dist y₂ b = dist y₂ b₀`, then `y₁ - y₂ ⊥ b - b₀`. -/
lemma inner_sub_eq_zero_of_equidist {m : ℕ} {y₁ y₂ b b₀ : ℝ^m}
    (h1 : dist y₁ b = dist y₁ b₀) (h2 : dist y₂ b = dist y₂ b₀) :
    inner ℝ (y₁ - y₂) (b - b₀) = 0 := by
  have e1 : ‖y₁ - b‖ ^ 2 = ‖y₁ - b₀‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h1]
  have e2 : ‖y₂ - b‖ ^ 2 = ‖y₂ - b₀‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h2]
  rw [norm_sub_sq_real, norm_sub_sq_real] at e1 e2
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- Three collinear points equidistant from a fourth point cannot be pairwise distinct. -/
lemma collinear_equidist_not_three_distinct {m : ℕ} {y₁ y₂ y₃ b : ℝ^m} {c : ℝ}
    (hc : y₃ - y₁ = c • (y₂ - y₁))
    (h12 : dist y₁ b = dist y₂ b)
    (h13 : dist y₁ b = dist y₃ b) :
    y₁ = y₂ ∨ y₂ = y₃ ∨ y₁ = y₃ := by
  by_cases hv : y₂ - y₁ = 0
  · exact Or.inl (sub_eq_zero.mp hv).symm
  · set v := y₂ - y₁ with hv_def
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have e2 : ‖(y₁ - b) + v‖ ^ 2 = ‖y₁ - b‖ ^ 2 := by
      have : (y₁ - b) + v = y₂ - b := by simp [hv_def]
      rw [this, ← dist_eq_norm, ← dist_eq_norm, h12]
    have e3 : ‖(y₁ - b) + c • v‖ ^ 2 = ‖y₁ - b‖ ^ 2 := by
      have : (y₁ - b) + c • v = y₃ - b := by rw [← hc]; abel
      rw [this, ← dist_eq_norm, ← dist_eq_norm, h13]
    rw [norm_add_sq_real] at e2 e3
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at e3
    have hquad : (c ^ 2 - c) * ‖v‖ ^ 2 = 0 := by linear_combination e3 - c * e2
    have hc01 : c = 1 ∨ c = 0 := by
      have h0 : c ^ 2 - c = 0 := (mul_eq_zero.mp hquad).resolve_right (ne_of_gt hv_pos)
      have h1 : c * (c - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact Or.inr h
      · exact Or.inl (sub_eq_zero.mp h)
    rcases hc01 with rfl | rfl
    · simp only [one_smul] at hc
      exact Or.inr (Or.inl (sub_left_inj.mp hc).symm)
    · simp only [zero_smul] at hc
      exact Or.inr (Or.inr (sub_eq_zero.mp hc).symm)

/-- A map from a set `A` into a finite type `β` whose fibers have size at most 2 implies
`A.Finite` and `A.ncard ≤ 2 * Fintype.card β`. -/
lemma ncard_le_two_mul_of_fiber_le_two {α β : Type*} [Fintype β] {A : Set α} (φ : α → β)
    (hfib : ∀ y₁ ∈ A, ∀ y₂ ∈ A, ∀ y₃ ∈ A,
      φ y₁ = φ y₂ → φ y₁ = φ y₃ → y₁ = y₂ ∨ y₂ = y₃ ∨ y₁ = y₃) :
    A.Finite ∧ A.ncard ≤ 2 * Fintype.card β := by
  classical
  have hfin_fib : ∀ g : β, ({y ∈ A | φ y = g}).Finite ∧ ({y ∈ A | φ y = g}).ncard ≤ 2 := by
    intro g
    by_cases h1 : ∃ y₁ ∈ A, φ y₁ = g
    · rcases h1 with ⟨y₁, hy₁A, hy₁g⟩
      by_cases h2 : ∃ y₂ ∈ A, φ y₂ = g ∧ y₂ ≠ y₁
      · rcases h2 with ⟨y₂, hy₂A, hy₂g, hne⟩
        have hsub : {y ∈ A | φ y = g} ⊆ {y₁, y₂} := by
          intro y ⟨hyA, hyg⟩
          rcases hfib y₁ hy₁A y₂ hy₂A y hyA (hy₁g.trans hy₂g.symm) (hy₁g.trans hyg.symm) with
            h | h | h
          · exact (hne h.symm).elim
          · exact Or.inr h.symm
          · exact Or.inl h.symm
        have hfin : ({y ∈ A | φ y = g}).Finite := (Set.toFinite {y₁, y₂}).subset hsub
        refine ⟨hfin, ?_⟩
        calc ({y ∈ A | φ y = g}).ncard
            ≤ ({y₁, y₂} : Set α).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ ({y₂} : Set α).ncard + 1 := Set.ncard_insert_le y₁ {y₂}
          _ = 2 := by simp
      · push Not at h2
        have hsub : {y ∈ A | φ y = g} ⊆ {y₁} := by
          intro y ⟨hyA, hyg⟩
          exact h2 y hyA hyg
        have hfin : ({y ∈ A | φ y = g}).Finite := (Set.finite_singleton y₁).subset hsub
        refine ⟨hfin, ?_⟩
        calc ({y ∈ A | φ y = g}).ncard
            ≤ ({y₁} : Set α).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton y₁)
          _ ≤ 2 := by simp
    · push Not at h1
      have hemp : {y ∈ A | φ y = g} = ∅ := by
        ext y; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hyA, hyg⟩
        exact h1 y hyA hyg
      rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
  have hA_eq : A = ⋃ g : β, {y ∈ A | φ y = g} := by
    ext y; simp
  have hA_fin : A.Finite := by
    rw [hA_eq]
    exact Set.finite_iUnion fun g => (hfin_fib g).1
  let F : Finset α := hA_fin.toFinset
  have hF_card : A.ncard = F.card := by
    rw [← Set.ncard_coe_finset F]
    congr 1
    ext x
    simp [F]
  refine ⟨hA_fin, ?_⟩
  rw [hF_card]
  have hF_le : F.card ≤ ∑ g : β, (F.filter fun y => φ y = g).card := by
    have : F = Finset.univ.biUnion (fun g : β => F.filter fun y => φ y = g) := by
      ext y; simp
    conv_lhs => rw [this]
    exact Finset.card_biUnion_le
  calc F.card
      ≤ ∑ g : β, (F.filter fun y => φ y = g).card := hF_le
    _ ≤ ∑ _g : β, 2 := by
      apply Finset.sum_le_sum
      intro g _
      have heq : ((F.filter fun y => φ y = g) : Set α) = {y ∈ A | φ y = g} := by
        ext y; simp [F]
      rw [← Set.ncard_coe_finset, heq]
      exact (hfin_fib g).2
    _ = 2 * Fintype.card β := by simp [mul_comm]

/-- Every isosceles set in `ℝ^n` is finite and has cardinality bounded above by
`2 * ((n + 1) ^ 2 + 1) ^ (n + 1)`.
This elementary affine-basis + distance-pattern proof establishes both `A.Finite`
and `BddAbove` for `le_csSup`. -/
theorem isosceles_ncard_le (n : ℕ) (A : Set (ℝ^n)) (hA : Erdos503.Set.IsIsosceles A) :
    A.Finite ∧ A.ncard ≤ 2 * ((n + 1) ^ 2 + 1) ^ (n + 1) := by
  classical
  obtain ⟨⟨a₀, ha₀⟩⟩ := hA.1
  let S : Set (ℝ^n) := (fun x => x - a₀) '' A
  obtain ⟨t, htS, ht_span_eq, ht_li⟩ := exists_linearIndependent ℝ S
  have ht_fin : t.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (lt_of_le_of_lt ht_li.cardinal_le_rank (Module.rank_lt_aleph0 ℝ _))
  have ht_ncard : t.ncard ≤ n := by
    let _ : Fintype t := ht_fin.fintype
    have h2 : Fintype.card t ≤ Module.finrank ℝ (ℝ^n) := ht_li.fintype_card_le_finrank
    rw [finrank_euclideanSpace_fin] at h2
    rw [Set.ncard_eq_toFinset_card t ht_fin, Set.Finite.card_toFinset]
    exact h2
  have hpre : ∀ v : t, ∃ x ∈ A, x - a₀ = v.1 := fun v => htS v.2
  choose pre hpreA hpreEq using hpre
  let B₀ : Finset (ℝ^n) :=
    insert a₀ (ht_fin.toFinset.attach.image fun v => pre ⟨v.1, (ht_fin.mem_toFinset).mp v.2⟩)
  have ha₀B : a₀ ∈ B₀ := Finset.mem_insert_self _ _
  have hB₀A : (B₀ : Set (ℝ^n)) ⊆ A := by
    intro x hx
    simp only [B₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists] at hx
    rcases hx with rfl | ⟨v, hv, rfl⟩
    · exact ha₀
    · exact hpreA ⟨v, (ht_fin.mem_toFinset).mp hv⟩
  have hB₀_card : B₀.card ≤ n + 1 := by
    calc B₀.card
        ≤ (ht_fin.toFinset.attach.image _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ht_fin.toFinset.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = ht_fin.toFinset.card + 1 := by simp
      _ = t.ncard + 1 := by rw [Set.ncard_eq_toFinset_card t ht_fin]
      _ ≤ n + 1 := Nat.add_le_add_right ht_ncard 1
  let V : Submodule ℝ (ℝ^n) := Submodule.span ℝ ((fun b => b - a₀) '' (B₀ : Set (ℝ^n)))
  have hAV : ∀ y ∈ A, y - a₀ ∈ V := by
    intro y hy
    have hmem : y - a₀ ∈ Submodule.span ℝ t := by
      rw [ht_span_eq]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    refine Submodule.span_mono ?_ hmem
    intro v hv
    refine ⟨pre ⟨v, hv⟩, ?_, hpreEq ⟨v, hv⟩⟩
    simp only [B₀, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    right
    exact ⟨v, (ht_fin.mem_toFinset).mpr hv, rfl⟩
  let D : Finset ℝ := (B₀ ×ˢ B₀).image (fun p => dist p.1 p.2)
  have h0D : (0 : ℝ) ∈ D := by
    rw [Finset.mem_image]
    exact ⟨(a₀, a₀), Finset.mem_product.mpr ⟨ha₀B, ha₀B⟩, dist_self a₀⟩
  have hD_card : D.card ≤ (n + 1) ^ 2 := by
    calc D.card
        ≤ (B₀ ×ˢ B₀).card := Finset.card_image_le
      _ = B₀.card * B₀.card := Finset.card_product B₀ B₀
      _ = B₀.card ^ 2 := (sq _).symm
      _ ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hB₀_card 2
  let φ : ℝ^n → (B₀ → Option D) := fun y b =>
    if h : dist y b.1 ∈ D then some ⟨dist y b.1, h⟩ else none
  have hnone_equidist : ∀ y ∈ A, ∀ b b' : B₀,
      φ y b = none → φ y b' = none → dist y b.1 = dist y b'.1 := by
    intro y hy b b' hb hb'
    by_cases hbb : b = b'
    · rw [hbb]
    · have hb_nmem : dist y b.1 ∉ D := by
        intro h; simp [φ, h] at hb
      have hb'_nmem : dist y b'.1 ∉ D := by
        intro h; simp [φ, h] at hb'
      have hyb : y ≠ b.1 := fun h => hb_nmem (by rw [h, dist_self]; exact h0D)
      have hyb' : y ≠ b'.1 := fun h => hb'_nmem (by rw [h, dist_self]; exact h0D)
      have hbb' : b.1 ≠ b'.1 := fun h => hbb (Subtype.ext h)
      have hdist_in : dist b.1 b'.1 ∈ D := by
        rw [Finset.mem_image]
        exact ⟨(b.1, b'.1), Finset.mem_product.mpr ⟨b.2, b'.2⟩, rfl⟩
      have hiso := hA.2 hy (hB₀A b.2) (hB₀A b'.2) hyb hbb' hyb'
      unfold IsIsosceles at hiso
      rcases hiso with h | h | h
      · exact (hb_nmem (h ▸ hdist_in)).elim
      · exact (hb'_nmem (by rw [dist_comm, ← h]; exact hdist_in)).elim
      · rw [dist_comm] at h; exact h.symm
  have hsome_eq : ∀ y₁ y₂ : ℝ^n, ∀ b : B₀,
      φ y₁ b = φ y₂ b → φ y₁ b ≠ none → dist y₁ b.1 = dist y₂ b.1 := by
    intro y₁ y₂ b heq hne
    simp only [φ] at heq hne
    split_ifs at heq hne with h1 h2
    · exact congrArg (fun o => o.getD ⟨0, h0D⟩ |>.1) heq
    · exact (hne rfl).elim
  have hfib : ∀ y₁ ∈ A, ∀ y₂ ∈ A, ∀ y₃ ∈ A,
      φ y₁ = φ y₂ → φ y₁ = φ y₃ → y₁ = y₂ ∨ y₂ = y₃ ∨ y₁ = y₃ := by
    intro y₁ hy₁ y₂ hy₂ y₃ hy₃ h12 h13
    have hV12 : y₁ - y₂ ∈ V := by
      have : y₁ - y₂ = (y₁ - a₀) - (y₂ - a₀) := by abel
      rw [this]; exact V.sub_mem (hAV y₁ hy₁) (hAV y₂ hy₂)
    by_cases hall_none : ∀ b : B₀, φ y₁ b = none
    · left
      have horth : ∀ b ∈ B₀, inner ℝ (y₁ - y₂) (b - a₀) = 0 := by
        intro b hb
        have e1 := hnone_equidist y₁ hy₁ ⟨b, hb⟩ ⟨a₀, ha₀B⟩ (hall_none ⟨b, hb⟩) (hall_none ⟨a₀, ha₀B⟩)
        have e2 := hnone_equidist y₂ hy₂ ⟨b, hb⟩ ⟨a₀, ha₀B⟩
          (by rw [← h12]; exact hall_none ⟨b, hb⟩) (by rw [← h12]; exact hall_none ⟨a₀, ha₀B⟩)
        exact inner_sub_eq_zero_of_equidist e1 e2
      have hself : inner ℝ (y₁ - y₂) (y₁ - y₂) = 0 := by
        have hmem : y₁ - y₂ ∈ Vᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨b, hb, rfl⟩; rw [real_inner_comm]; exact horth b hb
          · simp
          · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
          · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
        exact (Submodule.mem_orthogonal V (y₁ - y₂)).mp hmem (y₁ - y₂) hV12
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    · push Not at hall_none
      obtain ⟨b₁, hb₁_some⟩ := hall_none
      by_cases hall_some : ∀ b : B₀, φ y₁ b ≠ none
      · left
        have horth : ∀ b ∈ B₀, inner ℝ (y₁ - y₂) (b - a₀) = 0 := by
          intro b hb
          have e1 := hsome_eq y₁ y₂ ⟨b, hb⟩ (congrFun h12 _) (hall_some ⟨b, hb⟩)
          have e2 := hsome_eq y₁ y₂ ⟨a₀, ha₀B⟩ (congrFun h12 _) (hall_some ⟨a₀, ha₀B⟩)
          exact inner_sub_eq_zero_of_dist_eq e1 e2
        have hself : inner ℝ (y₁ - y₂) (y₁ - y₂) = 0 := by
          have hmem : y₁ - y₂ ∈ Vᗮ := by
            rw [Submodule.mem_orthogonal]
            intro u hu
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨b, hb, rfl⟩; rw [real_inner_comm]; exact horth b hb
            · simp
            · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
            · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
          exact (Submodule.mem_orthogonal V (y₁ - y₂)).mp hmem (y₁ - y₂) hV12
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
      · push Not at hall_some
        obtain ⟨b₀, hb₀_none⟩ := hall_some
        let W : Submodule ℝ (ℝ^n) := Submodule.span ℝ
          ({v | ∃ b : B₀, φ y₁ b ≠ none ∧ v = b.1 - b₁.1} ∪
           {v | ∃ b : B₀, φ y₁ b = none ∧ v = b.1 - b₀.1})
        let u : ℝ^n := b₀.1 - b₁.1
        have hV_le : V ≤ W ⊔ Submodule.span ℝ {u} := by
          rw [Submodule.span_le]
          rintro _ ⟨b, hb, rfl⟩
          have hdecomp : ∀ x : B₀, x.1 - b₁.1 ∈ W ⊔ Submodule.span ℝ {u} := by
            intro x
            by_cases hx : φ y₁ x = none
            · have h1 : x.1 - b₀.1 ∈ W :=
                Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
              have h2 : u ∈ Submodule.span ℝ {u} := Submodule.subset_span rfl
              have hsum : x.1 - b₁.1 = (x.1 - b₀.1) + u := by simp [u]
              rw [hsum]
              exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
            · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩))
          change b - a₀ ∈ W ⊔ Submodule.span ℝ {u}
          have hba : b - a₀ = (b - b₁.1) - (a₀ - b₁.1) := by abel
          rw [hba]
          exact Submodule.sub_mem _ (hdecomp ⟨b, hb⟩) (hdecomp ⟨a₀, ha₀B⟩)
        have horth_W : ∀ y ∈ A, φ y₁ = φ y → y - y₁ ∈ Wᗮ := by
          intro y hy hφy
          rw [Submodule.mem_orthogonal]
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro v (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
            · rw [real_inner_comm]
              have e1 := hsome_eq y₁ y b (congrFun hφy b) hb
              have e2 := hsome_eq y₁ y b₁ (congrFun hφy b₁) hb₁_some
              have := inner_sub_eq_zero_of_dist_eq e1 e2
              have hneg : y - y₁ = -(y₁ - y) := by abel
              rw [hneg, inner_neg_left, this, neg_zero]
            · rw [real_inner_comm]
              have e1 := hnone_equidist y₁ hy₁ b b₀ hb hb₀_none
              have e2 := hnone_equidist y hy b b₀ (by rw [← hφy]; exact hb)
                (by rw [← hφy]; exact hb₀_none)
              have := inner_sub_eq_zero_of_equidist e1 e2
              have hneg : y - y₁ = -(y₁ - y) := by abel
              rw [hneg, inner_neg_left, this, neg_zero]
          · simp
          · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
          · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
        have hv₂_W : y₂ - y₁ ∈ Wᗮ := horth_W y₂ hy₂ h12
        have hv₃_W : y₃ - y₁ ∈ Wᗮ := horth_W y₃ hy₃ h13
        have hv₂_V : y₂ - y₁ ∈ W ⊔ Submodule.span ℝ {u} := by
          apply hV_le
          have : y₂ - y₁ = (y₂ - a₀) - (y₁ - a₀) := by abel
          rw [this]; exact V.sub_mem (hAV y₂ hy₂) (hAV y₁ hy₁)
        have hv₃_V : y₃ - y₁ ∈ W ⊔ Submodule.span ℝ {u} := by
          apply hV_le
          have : y₃ - y₁ = (y₃ - a₀) - (y₁ - a₀) := by abel
          rw [this]; exact V.sub_mem (hAV y₃ hy₃) (hAV y₁ hy₁)
        rw [Submodule.mem_sup] at hv₂_V hv₃_V
        rcases hv₂_V with ⟨w₂, hw₂, z₂, hz₂, heq₂⟩
        rcases hv₃_V with ⟨w₃, hw₃, z₃, hz₃, heq₃⟩
        rw [Submodule.mem_span_singleton] at hz₂ hz₃
        rcases hz₂ with ⟨t₂, rfl⟩
        rcases hz₃ with ⟨t₃, rfl⟩
        by_cases ht₂ : t₂ = 0
        · left
          rw [ht₂, zero_smul, add_zero] at heq₂
          have hmem : y₂ - y₁ ∈ W := heq₂ ▸ hw₂
          have h0 : inner ℝ (y₂ - y₁) (y₂ - y₁) = 0 :=
            (Submodule.mem_orthogonal W (y₂ - y₁)).mp hv₂_W _ hmem
          exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
        · have hlin : t₃ • (y₂ - y₁) - t₂ • (y₃ - y₁) = 0 := by
            have hmemW : t₃ • (y₂ - y₁) - t₂ • (y₃ - y₁) ∈ W := by
              have : t₃ • (y₂ - y₁) - t₂ • (y₃ - y₁) = t₃ • w₂ - t₂ • w₃ := by
                rw [← heq₂, ← heq₃, smul_add, smul_add, smul_smul, smul_smul, mul_comm t₃ t₂]
                abel
              rw [this]
              exact W.sub_mem (W.smul_mem t₃ hw₂) (W.smul_mem t₂ hw₃)
            have hmemO : t₃ • (y₂ - y₁) - t₂ • (y₃ - y₁) ∈ Wᗮ :=
              Wᗮ.sub_mem (Wᗮ.smul_mem t₃ hv₂_W) (Wᗮ.smul_mem t₂ hv₃_W)
            exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal W _).mp hmemO _ hmemW)
          have hc : y₃ - y₁ = (t₃ / t₂) • (y₂ - y₁) := by
            have h1 : t₂ • (y₃ - y₁) = t₃ • (y₂ - y₁) := (sub_eq_zero.mp hlin).symm
            rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ ht₂, one_smul]
          have hd12 : dist y₁ b₁.1 = dist y₂ b₁.1 := hsome_eq y₁ y₂ b₁ (congrFun h12 b₁) hb₁_some
          have hd13 : dist y₁ b₁.1 = dist y₃ b₁.1 := hsome_eq y₁ y₃ b₁ (congrFun h13 b₁) hb₁_some
          exact collinear_equidist_not_three_distinct hc hd12 hd13
  have hbound := ncard_le_two_mul_of_fiber_le_two φ hfib
  refine ⟨hbound.1, ?_⟩
  calc A.ncard
      ≤ 2 * Fintype.card (B₀ → Option D) := hbound.2
    _ = 2 * (D.card + 1) ^ B₀.card := by
      simp [Fintype.card_option]
    _ ≤ 2 * ((n + 1) ^ 2 + 1) ^ (n + 1) := by
      apply Nat.mul_le_mul_left
      calc (D.card + 1) ^ B₀.card
          ≤ ((n + 1) ^ 2 + 1) ^ B₀.card := Nat.pow_le_pow_left (Nat.add_le_add_right hD_card 1) _
        _ ≤ ((n + 1) ^ 2 + 1) ^ (n + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) hB₀_card

/-- The set of cardinalities of isosceles sets in `ℝ^n` is bounded above. -/
theorem isosceles_bddAbove (n : ℕ) :
    BddAbove {(A.ncard) | (A : Set (ℝ^n)) (_hA : Erdos503.Set.IsIsosceles A)} := by
  refine ⟨2 * ((n + 1) ^ 2 + 1) ^ (n + 1), ?_⟩
  rintro m ⟨A, hA, rfl⟩
  exact (isosceles_ncard_le n A hA).2

/-! ## Part 1: General Dimension Lower Bounds — `C(n+1, 2)` and `C(n+1, 2) + 1` -/

/-- Indicator vector of a 2-element subset `s ⊆ Fin m` in `ℝ^m`. -/
noncomputable def pairVec {m : ℕ} (s : Finset (Fin m)) : ℝ^m :=
  WithLp.equiv 2 (Fin m → ℝ) |>.symm (fun k => if k ∈ s then 1 else 0)

lemma pairVec_apply {m : ℕ} (s : Finset (Fin m)) (k : Fin m) :
    pairVec s k = if k ∈ s then 1 else 0 := rfl

lemma pairVec_injective {m : ℕ} : Function.Injective (@pairVec m) := by
  intro s t h
  ext k
  have hk := congrFun (congrArg (WithLp.equiv 2 (Fin m → ℝ)) h) k
  simp only [pairVec, Equiv.apply_symm_apply] at hk
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp_all

lemma pairVec_sum {m : ℕ} {s : Finset (Fin m)} (hs : s.card = 2) :
    ∑ k : Fin m, pairVec s k = 2 := by
  simp only [pairVec_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
  norm_num

lemma pairVec_dist_sq {m : ℕ} {s t : Finset (Fin m)} (hs : s.card = 2) (ht : t.card = 2)
    (hne : s ≠ t) :
    dist (pairVec s) (pairVec t) ^ 2 = 2 ∨ dist (pairVec s) (pairVec t) ^ 2 = 4 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ k : Fin m,
      (pairVec s k - pairVec t k) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) + (if k ∈ t then 1 else 0) -
          2 * (if k ∈ s ∩ t then 1 else 0) := by
    intro k
    by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ t
    · simp [pairVec_apply, h1, h2]; norm_num
    · simp [pairVec_apply, h1, h2]
    · simp [pairVec_apply, h1, h2]
    · simp [pairVec_apply, h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs, ht]
  have hlt : (s ∩ t).card < 2 := by
    by_contra hge
    push Not at hge
    have heq1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  have h01 : (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 := by omega
  rcases h01 with h0 | h1
  · right; rw [h0]; norm_num
  · left; rw [h1]; norm_num

/-- All-ones vector in `ℝ^m`. -/
noncomputable def onesVec (m : ℕ) : ℝ^m :=
  WithLp.equiv 2 (Fin m → ℝ) |>.symm (fun _ => 1)

lemma onesVec_ne_zero (n : ℕ) : onesVec (n + 1) ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin (n + 1) → ℝ)) h) 0
  simp [onesVec] at h0

lemma inner_onesVec {m : ℕ} (x : ℝ^m) : inner ℝ (onesVec m) x = ∑ k : Fin m, x k := by
  rw [PiLp.inner_apply]
  congr 1; ext k
  simp [onesVec]

/-- Centroid `(2/(n+1), ..., 2/(n+1)) ∈ ℝ^(n+1)` of the simplex edge midpoints. -/
noncomputable def centroidVec (n : ℕ) : ℝ^(n + 1) :=
  WithLp.equiv 2 (Fin (n + 1) → ℝ) |>.symm (fun _ => 2 / (n + 1 : ℝ))

lemma centroidVec_sum (n : ℕ) : ∑ k : Fin (n + 1), centroidVec n k = 2 := by
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [centroidVec, WithLp.equiv_symm_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

lemma dist_sq_pairVec_centroid (n : ℕ) {s : Finset (Fin (n + 1))} (hs : s.card = 2) :
    dist (pairVec s) (centroidVec n) ^ 2 = 2 - 4 / (n + 1 : ℝ) := by
  rw [euclidean_dist_sq]
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hterm : ∀ k : Fin (n + 1),
      (pairVec s k - centroidVec n k) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) * (1 - 4 / (n + 1 : ℝ)) + (2 / (n + 1 : ℝ)) ^ 2 := by
    intro k
    by_cases hk : k ∈ s
    · simp [pairVec_apply, centroidVec, hk]; ring
    · simp [pairVec_apply, centroidVec, hk]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hs, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- For every `n ≥ 1`, there exists an isosceles set in `ℝ^n` of cardinality `C(n+1, 2)`
(the edge midpoints of a regular `n`-simplex). -/
theorem simplex_midpoints_isosceles (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : Set (ℝ^n), Erdos503.Set.IsIsosceles A ∧ A.ncard = (n + 1).choose 2 := by
  let P : Finset (Finset (Fin (n + 1))) := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
  let S : Finset (ℝ^(n + 1)) := P.image pairVec
  have hS_card : S.card = (n + 1).choose 2 := by
    rw [Finset.card_image_of_injective _ pairVec_injective, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, hS_card]
    exact Nat.choose_pos (by omega)
  have hS_hyp : ∀ x ∈ S, inner ℝ (onesVec (n + 1)) x = 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rw [inner_onesVec]
    exact pairVec_sum (Finset.mem_powersetCard.mp hs).2
  have hS_iso : Erdos503.Set.Triplewise (S : Set (ℝ^(n + 1))) (IsIsosceles · · ·) := by
    apply triplewise_isIsosceles_of_two_dist_sq (d₁ := 2) (d₂ := 4)
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    exact pairVec_dist_sq (Finset.mem_powersetCard.mp hs).2
      (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg pairVec h))
  obtain ⟨A, hA_iso, hA_card⟩ :=
    exists_isosceles_of_hyperplane_finset (onesVec_ne_zero n) S hS_ne hS_hyp hS_iso
  exact ⟨A, hA_iso, hA_card.trans hS_card⟩

/-- Tighter general construction: for EVERY `n : ℕ`, there exists an isosceles set in `ℝ^n`
of cardinality `C(n+1, 2) + 1` (simplex edge midpoints + centroid for `n ≥ 2`, `{0}` for `n = 0`,
`{0, 1}` for `n = 1`). -/
theorem simplex_midpoints_plus_centroid_isosceles (n : ℕ) :
    ∃ A : Set (ℝ^n), Erdos503.Set.IsIsosceles A ∧ A.ncard = (n + 1).choose 2 + 1 := by
  match n with
  | 0 =>
    refine ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, ?_⟩, by simp⟩
    intro x hx y hy z hz hxy _ _
    simp only [Set.mem_singleton_iff] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | 1 =>
    let p₀ : ℝ^1 := 0
    let p₁ : ℝ^1 := onesVec 1
    have hne : p₀ ≠ p₁ := (onesVec_ne_zero 0).symm
    refine ⟨{p₀, p₁}, ⟨⟨⟨p₀, Or.inl rfl⟩⟩, ?_⟩, ?_⟩
    · intro x hx y hy z hz hxy hyz hxz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        first | exact (hxy rfl).elim | exact (hyz rfl).elim | exact (hxz rfl).elim
    · rw [Set.ncard_pair hne]; rfl
  | n + 2 =>
    let m := n + 2
    let P : Finset (Finset (Fin (m + 1))) := (Finset.univ : Finset (Fin (m + 1))).powersetCard 2
    let S : Finset (ℝ^(m + 1)) := P.image pairVec
    let c : ℝ^(m + 1) := centroidVec m
    have hc_not_mem : c ∉ S := by
      intro hc
      rcases Finset.mem_image.mp hc with ⟨s, _, hs⟩
      have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin (m + 1) → ℝ)) hs) 0
      simp only [pairVec, c, centroidVec, Equiv.apply_symm_apply] at h0
      have hm : (3 : ℝ) ≤ (m + 1 : ℝ) := by
        have : (3 : ℕ) ≤ m + 1 := by omega
        exact_mod_cast this
      split_ifs at h0
      · have : (2 : ℝ) = (m + 1 : ℝ) := by
          have hpos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
          field_simp at h0; linarith
        linarith
      · have hpos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
        have : (0 : ℝ) < 2 / (m + 1 : ℝ) := div_pos (by norm_num) hpos
        linarith
    let S' : Finset (ℝ^(m + 1)) := insert c S
    have hS'_card : S'.card = (m + 1).choose 2 + 1 := by
      rw [Finset.card_insert_of_notMem hc_not_mem, Finset.card_image_of_injective _ pairVec_injective,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hS'_ne : S'.Nonempty := Finset.insert_nonempty c S
    have hS'_hyp : ∀ x ∈ S', inner ℝ (onesVec (m + 1)) x = 2 := by
      intro x hx
      rw [inner_onesVec]
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact centroidVec_sum m
      · rcases Finset.mem_image.mp hxS with ⟨s, hs, rfl⟩
        exact pairVec_sum (Finset.mem_powersetCard.mp hs).2
    have hS_iso : Erdos503.Set.Triplewise (S : Set (ℝ^(m + 1))) (IsIsosceles · · ·) := by
      apply triplewise_isIsosceles_of_two_dist_sq (d₁ := 2) (d₂ := 4)
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      exact pairVec_dist_sq (Finset.mem_powersetCard.mp hs).2
        (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg pairVec h))
    have hS'_iso : Erdos503.Set.Triplewise (S' : Set (ℝ^(m + 1))) (IsIsosceles · · ·) := by
      have hcoe : (S' : Set (ℝ^(m + 1))) = insert c (S : Set (ℝ^(m + 1))) := Finset.coe_insert c S
      rw [hcoe]
      apply triplewise_isIsosceles_insert_center hS_iso (r := 2 - 4 / (m + 1 : ℝ))
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      exact dist_sq_pairVec_centroid m (Finset.mem_powersetCard.mp hs).2
    obtain ⟨A, hA_iso, hA_card⟩ :=
      exists_isosceles_of_hyperplane_finset (onesVec_ne_zero m) S' hS'_ne hS'_hyp hS'_iso
    exact ⟨A, hA_iso, hA_card.trans hS'_card⟩

/-- Tighter general lower bound on `sSup`: `C(n+1, 2) + 1 ≤ iso(n)` for every `n : ℕ`. -/
theorem erdos_503.variants.lower_bound_plus_one (n : ℕ) :
    (n + 1).choose 2 + 1 ≤
      sSup {(A.ncard) | (A : Set (ℝ^n)) (_hA : Erdos503.Set.IsIsosceles A)} := by
  obtain ⟨A, hA, hcard⟩ := simplex_midpoints_plus_centroid_isosceles n
  exact le_csSup (isosceles_bddAbove n) ⟨A, hA, hcard⟩

/-- Pre-PR-#6951 `sSup` lower bound corresponding to `erdos_503.variants.lower_bound`;
note that upstream `FormalConjectures/ErdosProblems/503.lean` replaced `sSup` with an existential
witness in PR #6951 (2026-11-01), which is directly witnessed by
`simplex_midpoints_plus_centroid_isosceles`. -/
theorem erdos_503.variants.lower_bound (n : ℕ) :
    (n + 1).choose 2 ≤
      sSup {(A.ncard) | (A : Set (ℝ^n)) (_hA : Erdos503.Set.IsIsosceles A)} :=
  le_trans (Nat.le_succ _) (erdos_503.variants.lower_bound_plus_one n)

/-- Post-PR-#6951 existential form matching current `FormalConjectures/ErdosProblems/503.lean`
(modulo local `Set.IsIsosceles` and `ℝ^n` definitions). -/
theorem erdos_503.variants.lower_bound_exists (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (_hA : Erdos503.Set.IsIsosceles A)}, (n + 1).choose 2 ≤ m := by
  obtain ⟨A, hA, hcard⟩ := simplex_midpoints_plus_centroid_isosceles n
  exact ⟨A.ncard, ⟨A, hA, rfl⟩, by omega⟩

/-! ## Part 2: Exact `R8` (`iso(8) ≥ 45`) — Lisoněk's Purely Rational 45-Point Construction in `ℚ^9` -/

/-- Lisoněk's Type B vector `-e_m + (1/3) 1_9 ∈ ℝ^9` (all coordinates in `{-2/3, 1/3}`). -/
noncomputable def lisonekB (m : Fin 9) : ℝ^9 :=
  WithLp.equiv 2 (Fin 9 → ℝ) |>.symm (fun k => if k = m then -2 / 3 else 1 / 3)

lemma lisonekB_apply (m k : Fin 9) :
    lisonekB m k = if k = m then -2 / 3 else 1 / 3 := rfl

lemma lisonekB_injective : Function.Injective lisonekB := by
  intro m₁ m₂ h
  have hm := congrFun (congrArg (WithLp.equiv 2 (Fin 9 → ℝ)) h) m₁
  simp only [lisonekB, Equiv.apply_symm_apply, ↓reduceIte] at hm
  by_contra hne
  have : m₁ ≠ m₂ := hne
  simp only [this, ↓reduceIte] at hm
  norm_num at hm

lemma lisonekB_sum (m : Fin 9) : ∑ k : Fin 9, lisonekB m k = 2 := by
  have hterm : ∀ k : Fin 9, lisonekB m k = (1 / 3 : ℝ) - (if k = m then 1 else 0) := by
    intro k
    by_cases hk : k = m
    · simp [lisonekB_apply, hk]; norm_num
    · simp [lisonekB_apply, hk]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

lemma lisonekB_dist_sq (m₁ m₂ : Fin 9) (hne : m₁ ≠ m₂) :
    dist (lisonekB m₁) (lisonekB m₂) ^ 2 = 2 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ k : Fin 9,
      (lisonekB m₁ k - lisonekB m₂ k) ^ 2 =
        (if k = m₁ then (1 : ℝ) else 0) + (if k = m₂ then 1 else 0) := by
    intro k
    by_cases h1 : k = m₁ <;> by_cases h2 : k = m₂
    · exact (hne (h1.symm.trans h2)).elim
    · subst h1; simp [lisonekB_apply, hne]; norm_num
    · subst h2; simp [lisonekB_apply, hne.symm]; norm_num
    · simp [lisonekB_apply, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

lemma lisonekAB_dist_sq {s : Finset (Fin 9)} (hs : s.card = 2) (m : Fin 9) :
    dist (pairVec s) (lisonekB m) ^ 2 = 2 ∨ dist (pairVec s) (lisonekB m) ^ 2 = 4 := by
  rw [euclidean_dist_sq]
  have hterm : ∀ k : Fin 9,
      (pairVec s k - lisonekB m k) ^ 2 =
        (1 / 9 : ℝ) + (1 / 3 : ℝ) * (if k ∈ s then 1 else 0) +
          (1 / 3 : ℝ) * (if k = m then 1 else 0) +
          2 * (if k ∈ s ∧ k = m then 1 else 0) := by
    intro k
    by_cases h2 : k = m
    · subst h2
      by_cases h1 : k ∈ s <;> (simp [pairVec_apply, lisonekB_apply, h1]; norm_num)
    · by_cases h1 : k ∈ s <;> (simp [pairVec_apply, lisonekB_apply, h1, h2]; norm_num)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq', Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hs]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hcm : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m).card =
      if m ∈ s then 1 else 0 := by
    by_cases hm : m ∈ s
    · have : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m) = {m} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      rw [this, Finset.card_singleton]; simp [hm]
    · have : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hks hkm; exact hm (hkm ▸ hks)
      rw [this, Finset.card_empty]; simp [hm]
  rw [hcm]
  by_cases hm : m ∈ s
  · right; simp [hm]; norm_num
  · left; simp [hm]; norm_num

/-- Lisoněk's 45-point purely rational 2-distance set in the hyperplane `∑ x_k = 2` of `ℝ^9`. -/
noncomputable def lisonek45 : Finset (ℝ^9) :=
  ((Finset.univ : Finset (Fin 9)).powersetCard 2).image pairVec ∪
  (Finset.univ : Finset (Fin 9)).image lisonekB

lemma lisonek45_disjoint :
    Disjoint
      (((Finset.univ : Finset (Fin 9)).powersetCard 2).image pairVec)
      ((Finset.univ : Finset (Fin 9)).image lisonekB) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_image.mp hxA with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨m, _, hm⟩
  have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin 9 → ℝ)) hm) 0
  simp only [pairVec, lisonekB, Equiv.apply_symm_apply] at h0
  split_ifs at h0 <;> norm_num at h0

/-- Lisoněk's set has exact cardinality `45 = 36 + 9`. -/
theorem lisonek45_card : lisonek45.card = 45 := by
  rw [lisonek45, Finset.card_union_of_disjoint lisonek45_disjoint,
    Finset.card_image_of_injective _ pairVec_injective,
    Finset.card_image_of_injective _ lisonekB_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

/-- Every pair of distinct points in Lisoněk's 45-point set has squared distance in `{2, 4}`. -/
theorem lisonek45_two_dist_sq :
    ∀ x ∈ lisonek45, ∀ y ∈ lisonek45, x ≠ y → dist x y ^ 2 = 2 ∨ dist x y ^ 2 = 4 := by
  intro x hx y hy hxy
  rw [lisonek45, Finset.mem_union] at hx hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · rcases Finset.mem_image.mp hxA with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hyA with ⟨t, ht, rfl⟩
    exact pairVec_dist_sq (Finset.mem_powersetCard.mp hs).2
      (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg pairVec h))
  · rcases Finset.mem_image.mp hxA with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hyB with ⟨m, _, rfl⟩
    exact lisonekAB_dist_sq (Finset.mem_powersetCard.mp hs).2 m
  · rcases Finset.mem_image.mp hxB with ⟨m, _, rfl⟩
    rcases Finset.mem_image.mp hyA with ⟨s, hs, rfl⟩
    rw [dist_comm]
    exact lisonekAB_dist_sq (Finset.mem_powersetCard.mp hs).2 m
  · rcases Finset.mem_image.mp hxB with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hyB with ⟨m₂, _, rfl⟩
    exact Or.inl (lisonekB_dist_sq m₁ m₂ (fun h => hxy (congrArg lisonekB h)))

/-- There exists an isosceles set in `ℝ^8` of cardinality `45` (matching Blokhuis's tight
`C(10, 2) = 45` upper bound). -/
theorem exists_isosceles_R8_45 :
    ∃ A : Set (ℝ^8), Erdos503.Set.IsIsosceles A ∧ A.ncard = 45 := by
  have hne : lisonek45.Nonempty := by rw [← Finset.card_pos, lisonek45_card]; omega
  have hhyp : ∀ x ∈ lisonek45, inner ℝ (onesVec 9) x = 2 := by
    intro x hx
    rw [inner_onesVec]
    rw [lisonek45, Finset.mem_union] at hx
    rcases hx with hxA | hxB
    · rcases Finset.mem_image.mp hxA with ⟨s, hs, rfl⟩
      exact pairVec_sum (Finset.mem_powersetCard.mp hs).2
    · rcases Finset.mem_image.mp hxB with ⟨m, _, rfl⟩
      exact lisonekB_sum m
  have hiso : Erdos503.Set.Triplewise (lisonek45 : Set (ℝ^9)) (IsIsosceles · · ·) :=
    triplewise_isIsosceles_of_two_dist_sq lisonek45_two_dist_sq
  obtain ⟨A, hA_iso, hA_card⟩ :=
    exists_isosceles_of_hyperplane_finset (onesVec_ne_zero 8) lisonek45 hne hhyp hiso
  exact ⟨A, hA_iso, hA_card.trans lisonek45_card⟩

/-- Exact `R8` lower bound on `sSup`: `45 ≤ iso(8)`. -/
theorem erdos_503.variants.R8_lower :
    45 ≤ sSup {(A.ncard) | (A : Set (ℝ^8)) (_hA : Erdos503.Set.IsIsosceles A)} := by
  obtain ⟨A, hA, hcard⟩ := exists_isosceles_R8_45
  exact le_csSup (isosceles_bddAbove 8) ⟨A, hA, hcard⟩

/-! ## Part 3: Exact `R6` (`iso(6) ≥ 28`) — Schläfli `2_{21}` (27 Spherical Points) + Center -/

/-- Normal vector `(1, 1, 1, 1, 1, 1, 0) ∈ ℝ^7` defining the 6D hyperplane `∑_{k < 6} x_k = 2`. -/
noncomputable def schlafliNormal : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k => if k.val < 6 then 1 else 0)

lemma schlafliNormal_ne_zero : schlafliNormal ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) 0
  simp [schlafliNormal] at h0

lemma inner_schlafliNormal (x : ℝ^7) :
    inner ℝ schlafliNormal x = ∑ k : Fin 6, x k.castSucc := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [schlafliNormal, WithLp.equiv_symm_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceIte,
    Fin.val_last, lt_self_iff_false, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, add_zero]

/-- Type U vertices of Schläfli `2_{21}` (15 points): `e_i + e_j` (`0 ≤ i < j < 6`) with `x_6 = 0`. -/
noncomputable def schlafliU (s : Finset (Fin 6)) : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k =>
    if h : k.val < 6 then (if (⟨k.val, h⟩ : Fin 6) ∈ s then 1 else 0) else 0)

/-- Type V vertices of Schläfli `2_{21}` (12 points = 6 + 6):
`-1/2` at `m`, `+1/2` at `{0..5} \ {m}`, and `±√2/2` at index `6`. -/
noncomputable def schlafliV (σ : Bool) (m : Fin 6) : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k =>
    if h : k.val < 6 then (if (⟨k.val, h⟩ : Fin 6) = m then -1 / 2 else 1 / 2)
    else (if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)))

/-- Circumcenter `(1/3, 1/3, 1/3, 1/3, 1/3, 1/3, 0) ∈ ℝ^7` of the 27 Schläfli vertices. -/
noncomputable def schlafliCenter : ℝ^7 :=
  WithLp.equiv 2 (Fin 7 → ℝ) |>.symm (fun k => if k.val < 6 then 1 / 3 else 0)

lemma schlafliU_castSucc (s : Finset (Fin 6)) (k : Fin 6) :
    schlafliU s k.castSucc = if k ∈ s then 1 else 0 := by
  simp [schlafliU]

lemma schlafliU_last (s : Finset (Fin 6)) : schlafliU s (Fin.last 6) = 0 := by
  simp [schlafliU]

lemma schlafliV_castSucc (σ : Bool) (m k : Fin 6) :
    schlafliV σ m k.castSucc = if k = m then -1 / 2 else 1 / 2 := by
  simp [schlafliV]

lemma schlafliV_last (σ : Bool) (m : Fin 6) :
    schlafliV σ m (Fin.last 6) = if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2) := by
  simp [schlafliV]

lemma schlafliCenter_castSucc (k : Fin 6) : schlafliCenter k.castSucc = 1 / 3 := by
  simp [schlafliCenter]

lemma schlafliCenter_last : schlafliCenter (Fin.last 6) = 0 := by
  simp [schlafliCenter]

lemma schlafliU_injective : Function.Injective schlafliU := by
  intro s t h
  ext k
  have hk := congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) k.castSucc
  change schlafliU s k.castSucc = schlafliU t k.castSucc at hk
  rw [schlafliU_castSucc, schlafliU_castSucc] at hk
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp_all

lemma schlafliV_injective : Function.Injective (fun p : Bool × Fin 6 => schlafliV p.1 p.2) := by
  rintro ⟨σ₁, m₁⟩ ⟨σ₂, m₂⟩ h
  have hlast : schlafliV σ₁ m₁ (Fin.last 6) = schlafliV σ₂ m₂ (Fin.last 6) :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) (Fin.last 6)
  rw [schlafliV_last, schlafliV_last] at hlast
  have hσ : σ₁ = σ₂ := by
    cases σ₁ <;> cases σ₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hlast ⊢
    · have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
    · have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
  subst hσ
  have hm : schlafliV σ₁ m₁ m₁.castSucc = schlafliV σ₁ m₂ m₁.castSucc :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) h) m₁.castSucc
  rw [schlafliV_castSucc, schlafliV_castSucc] at hm
  simp only [↓reduceIte] at hm
  by_contra hne
  have hmne : m₁ ≠ m₂ := fun heq => hne (by rw [heq])
  simp only [hmne, ↓reduceIte] at hm
  norm_num at hm

lemma schlafliU_hyp {s : Finset (Fin 6)} (hs : s.card = 2) :
    inner ℝ schlafliNormal (schlafliU s) = 2 := by
  rw [inner_schlafliNormal]
  simp only [schlafliU_castSucc, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
  norm_num

lemma schlafliV_hyp (σ : Bool) (m : Fin 6) :
    inner ℝ schlafliNormal (schlafliV σ m) = 2 := by
  rw [inner_schlafliNormal]
  have hterm : ∀ k : Fin 6, schlafliV σ m k.castSucc = (1 / 2 : ℝ) - (if k = m then 1 else 0) := by
    intro k; rw [schlafliV_castSucc]; split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

lemma schlafliCenter_hyp : inner ℝ schlafliNormal schlafliCenter = 2 := by
  rw [inner_schlafliNormal]
  simp only [schlafliCenter_castSucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma schlafliUU_dist_sq {s t : Finset (Fin 6)} (hs : s.card = 2) (ht : t.card = 2) (hne : s ≠ t) :
    dist (schlafliU s) (schlafliU t) ^ 2 = 2 ∨ dist (schlafliU s) (schlafliU t) ^ 2 = 4 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliU_last, schlafliU_last]
  have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
  rw [h0, add_zero]
  have hterm : ∀ k : Fin 6,
      (schlafliU s k.castSucc - schlafliU t k.castSucc) ^ 2 =
        (if k ∈ s then (1 : ℝ) else 0) + (if k ∈ t then 1 else 0) -
          2 * (if k ∈ s ∩ t then 1 else 0) := by
    intro k; rw [schlafliU_castSucc, schlafliU_castSucc]
    by_cases h1 : k ∈ s <;> by_cases h2 : k ∈ t
    · simp [h1, h2]; norm_num
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs, ht]
  have hlt : (s ∩ t).card < 2 := by
    by_contra hge
    push Not at hge
    have heq1 : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)
  have h01 : (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 := by omega
  rcases h01 with h | h
  · right; rw [h]; norm_num
  · left; rw [h]; norm_num

lemma schlafliVV_dist_sq (σ₁ σ₂ : Bool) (m₁ m₂ : Fin 6) (hne : (σ₁, m₁) ≠ (σ₂, m₂)) :
    dist (schlafliV σ₁ m₁) (schlafliV σ₂ m₂) ^ 2 = 2 ∨
    dist (schlafliV σ₁ m₁) (schlafliV σ₂ m₂) ^ 2 = 4 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliV_last, schlafliV_last]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : ((if σ₁ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) -
      (if σ₂ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2))) ^ 2 =
      if σ₁ = σ₂ then 0 else 2 := by
    cases σ₁ <;> cases σ₂
    · simp
    · simp; nlinarith [hsq2]
    · simp
    · simp
  rw [hlast]
  by_cases hm : m₁ = m₂
  · subst hm
    have hσ : σ₁ ≠ σ₂ := fun h => hne (by rw [h])
    left
    simp [schlafliV_castSucc, hσ]
  · have hterm : ∀ k : Fin 6,
        (schlafliV σ₁ m₁ k.castSucc - schlafliV σ₂ m₂ k.castSucc) ^ 2 =
          (if k = m₁ then (1 : ℝ) else 0) + (if k = m₂ then 1 else 0) := by
      intro k; rw [schlafliV_castSucc, schlafliV_castSucc]
      by_cases h1 : k = m₁ <;> by_cases h2 : k = m₂
      · exact (hm (h1.symm.trans h2)).elim
      · subst h1; simp [hm]; norm_num
      · subst h2; simp [Ne.symm hm]; norm_num
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hσ : σ₁ = σ₂
    · left; simp [hσ]; norm_num
    · right; simp [hσ]; norm_num

lemma schlafliUV_dist_sq (s : Finset (Fin 6)) (σ : Bool) (m : Fin 6) :
    dist (schlafliU s) (schlafliV σ m) ^ 2 = 2 ∨ dist (schlafliU s) (schlafliV σ m) ^ 2 = 4 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliU_last, schlafliV_last]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : (0 - if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) ^ 2 = 1 / 2 := by
    cases σ <;> simp <;> nlinarith [hsq2]
  rw [hlast]
  have hterm : ∀ k : Fin 6,
      (schlafliU s k.castSucc - schlafliV σ m k.castSucc) ^ 2 =
        (1 / 4 : ℝ) + 2 * (if k ∈ s ∧ k = m then 1 else 0) := by
    intro k; rw [schlafliU_castSucc, schlafliV_castSucc]
    by_cases h2 : k = m
    · subst h2
      by_cases h1 : k ∈ s <;> simp [h1] <;> norm_num
    · by_cases h1 : k ∈ s <;> simp [h1, h2] <;> norm_num
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_boole]
  have hcm : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m).card =
      if m ∈ s then 1 else 0 := by
    by_cases hm : m ∈ s
    · have : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m) = {m} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
      rw [this, Finset.card_singleton]; simp [hm]
    · have : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hks hkm; exact hm (hkm ▸ hks)
      rw [this, Finset.card_empty]; simp [hm]
  rw [hcm]
  by_cases hm : m ∈ s
  · right; simp [hm]; norm_num
  · left; simp [hm]; norm_num

lemma schlafliU_center_dist_sq {s : Finset (Fin 6)} (hs : s.card = 2) :
    dist (schlafliU s) schlafliCenter ^ 2 = 4 / 3 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliU_last, schlafliCenter_last]
  have h0 : ((0 : ℝ) - 0) ^ 2 = 0 := by norm_num
  rw [h0, add_zero]
  have hterm : ∀ k : Fin 6,
      (schlafliU s k.castSucc - schlafliCenter k.castSucc) ^ 2 =
        (1 / 9 : ℝ) + (1 / 3 : ℝ) * (if k ∈ s then 1 else 0) := by
    intro k; rw [schlafliU_castSucc, schlafliCenter_castSucc]
    by_cases hk : k ∈ s <;> simp [hk] <;> norm_num
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hs]
  norm_num

lemma schlafliV_center_dist_sq (σ : Bool) (m : Fin 6) :
    dist (schlafliV σ m) schlafliCenter ^ 2 = 4 / 3 := by
  rw [euclidean_dist_sq, Fin.sum_univ_castSucc, schlafliV_last, schlafliCenter_last]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlast : ((if σ then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) - 0) ^ 2 = 1 / 2 := by
    cases σ <;> simp <;> nlinarith [hsq2]
  rw [hlast]
  have hterm : ∀ k : Fin 6,
      (schlafliV σ m k.castSucc - schlafliCenter k.castSucc) ^ 2 =
        (1 / 36 : ℝ) + (2 / 3 : ℝ) * (if k = m then 1 else 0) := by
    intro k; rw [schlafliV_castSucc, schlafliCenter_castSucc]
    by_cases hk : k = m <;> simp [hk] <;> norm_num
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  norm_num

/-- The 27 vertices of the Schläfli polytope `2_{21}` in the 6D hyperplane `∑_{k < 6} x_k = 2`
of `ℝ^7`. -/
noncomputable def schlafli27 : Finset (ℝ^7) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 2).image schlafliU ∪
  (Finset.univ : Finset (Bool × Fin 6)).image (fun p => schlafliV p.1 p.2)

lemma schlafli27_disjoint :
    Disjoint
      (((Finset.univ : Finset (Fin 6)).powersetCard 2).image schlafliU)
      ((Finset.univ : Finset (Bool × Fin 6)).image (fun p => schlafliV p.1 p.2)) := by
  rw [Finset.disjoint_left]
  intro x hxU hxV
  rcases Finset.mem_image.mp hxU with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, hm⟩
  have hlast : schlafliV σ m (Fin.last 6) = schlafliU s (Fin.last 6) :=
    congrFun (congrArg (WithLp.equiv 2 (Fin 7 → ℝ)) hm) (Fin.last 6)
  rw [schlafliV_last, schlafliU_last] at hlast
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  cases σ <;> simp only [↓reduceIte, Bool.false_eq_true] at hlast <;> linarith

/-- The Schläfli `2_{21}` polytope has exact cardinality `27 = 15 + 12`. -/
theorem schlafli27_card : schlafli27.card = 27 := by
  rw [schlafli27, Finset.card_union_of_disjoint schlafli27_disjoint,
    Finset.card_image_of_injective _ schlafliU_injective,
    Finset.card_image_of_injective _ schlafliV_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  decide

/-- Every pair of distinct vertices in Schläfli `2_{21}` has squared distance in `{2, 4}`. -/
theorem schlafli27_two_dist_sq :
    ∀ x ∈ schlafli27, ∀ y ∈ schlafli27, x ≠ y → dist x y ^ 2 = 2 ∨ dist x y ^ 2 = 4 := by
  intro x hx y hy hxy
  rw [schlafli27, Finset.mem_union] at hx hy
  rcases hx with hxU | hxV <;> rcases hy with hyU | hyV
  · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hyU with ⟨t, ht, rfl⟩
    exact schlafliUU_dist_sq (Finset.mem_powersetCard.mp hs).2
      (Finset.mem_powersetCard.mp ht).2 (fun h => hxy (congrArg schlafliU h))
  · rcases Finset.mem_image.mp hxU with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hyV with ⟨⟨σ, m⟩, _, rfl⟩
    exact schlafliUV_dist_sq s σ m
  · rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, rfl⟩
    rcases Finset.mem_image.mp hyU with ⟨s, _, rfl⟩
    rw [dist_comm]
    exact schlafliUV_dist_sq s σ m
  · rcases Finset.mem_image.mp hxV with ⟨⟨σ₁, m₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hyV with ⟨⟨σ₂, m₂⟩, _, rfl⟩
    exact schlafliVV_dist_sq σ₁ σ₂ m₁ m₂ (fun h => hxy (by cases h; rfl))

/-- All 27 vertices of Schläfli `2_{21}` lie on the sphere of squared radius `4/3` around
`schlafliCenter`. -/
theorem schlafli27_spherical :
    ∀ x ∈ schlafli27, dist x schlafliCenter ^ 2 = 4 / 3 := by
  intro x hx
  rw [schlafli27, Finset.mem_union] at hx
  rcases hx with hxU | hxV
  · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
    exact schlafliU_center_dist_sq (Finset.mem_powersetCard.mp hs).2
  · rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, rfl⟩
    exact schlafliV_center_dist_sq σ m

/-- There exists an isosceles set in `ℝ^6` of cardinality `28` (Schläfli `2_{21}` + center,
matching Blokhuis's tight `C(8, 2) = 28` upper bound). -/
theorem exists_isosceles_R6_28 :
    ∃ A : Set (ℝ^6), Erdos503.Set.IsIsosceles A ∧ A.ncard = 28 := by
  have hc_not_mem : schlafliCenter ∉ schlafli27 := by
    intro hc
    have h0 := schlafli27_spherical schlafliCenter hc
    rw [dist_self] at h0
    norm_num at h0
  let S28 : Finset (ℝ^7) := insert schlafliCenter schlafli27
  have hS28_card : S28.card = 28 := by
    rw [Finset.card_insert_of_notMem hc_not_mem, schlafli27_card]
  have hS28_ne : S28.Nonempty := Finset.insert_nonempty _ _
  have hS28_hyp : ∀ x ∈ S28, inner ℝ schlafliNormal x = 2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx27
    · exact schlafliCenter_hyp
    · rw [schlafli27, Finset.mem_union] at hx27
      rcases hx27 with hxU | hxV
      · rcases Finset.mem_image.mp hxU with ⟨s, hs, rfl⟩
        exact schlafliU_hyp (Finset.mem_powersetCard.mp hs).2
      · rcases Finset.mem_image.mp hxV with ⟨⟨σ, m⟩, _, rfl⟩
        exact schlafliV_hyp σ m
  have hS28_iso : Erdos503.Set.Triplewise (S28 : Set (ℝ^7)) (IsIsosceles · · ·) := by
    have hcoe : (S28 : Set (ℝ^7)) = insert schlafliCenter (schlafli27 : Set (ℝ^7)) :=
      Finset.coe_insert _ _
    rw [hcoe]
    exact triplewise_isIsosceles_insert_center
      (triplewise_isIsosceles_of_two_dist_sq schlafli27_two_dist_sq)
      schlafli27_spherical
  obtain ⟨A, hA_iso, hA_card⟩ :=
    exists_isosceles_of_hyperplane_finset schlafliNormal_ne_zero S28 hS28_ne hS28_hyp hS28_iso
  exact ⟨A, hA_iso, hA_card.trans hS28_card⟩

/-- Exact `R6` lower bound on `sSup`: `28 ≤ iso(6)`. -/
theorem erdos_503.variants.R6_lower :
    28 ≤ sSup {(A.ncard) | (A : Set (ℝ^6)) (_hA : Erdos503.Set.IsIsosceles A)} := by
  obtain ⟨A, hA, hcard⟩ := exists_isosceles_R6_28
  exact le_csSup (isosceles_bddAbove 6) ⟨A, hA, hcard⟩

/-! ## Part 4: Blokhuis Polynomial-Method Upper Bound (`iso(n) ≤ C(n+2, 2)`) and Exact `R6`/`R8` -/

section BlokhuisUpper

/-- Standard basis vector `e_j ∈ ℝ^n`. -/
private noncomputable def stdBasisVec {n : ℕ} (j : Fin n) : ℝ^n :=
  WithLp.equiv 2 (Fin n → ℝ) |>.symm (fun k => if k = j then 1 else 0)

private lemma stdBasisVec_apply {n : ℕ} (j k : Fin n) :
    stdBasisVec j k = if k = j then 1 else 0 := rfl

private lemma stdBasisVec_norm_sq {n : ℕ} (j : Fin n) : ‖stdBasisVec j‖ ^ 2 = 1 := by
  have h : ‖stdBasisVec j‖ ^ 2 = dist (stdBasisVec j) 0 ^ 2 := by rw [dist_zero_right]
  rw [h, euclidean_dist_sq]
  have hterm : ∀ k : Fin n, (stdBasisVec j k - (0 : ℝ^n) k) ^ 2 = if k = j then (1 : ℝ) else 0 := by
    intro k; by_cases hkj : k = j <;> simp [stdBasisVec_apply, hkj]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

private lemma inner_stdBasisVec {n : ℕ} (x : ℝ^n) (j : Fin n) :
    inner ℝ x (stdBasisVec j) = x j := by
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin n, inner ℝ (x k) (stdBasisVec j k) = if k = j then x k else 0 := by
    intro k; by_cases hkj : k = j <;> simp [stdBasisVec_apply, hkj]
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

/-- Generating `Finset` of degree `≤ 2` monomial functions on `ℝ^n`:
constant `1`, linear `y ↦ y i`, and quadratic `y ↦ y i * y j` (`i ≤ j`). -/
private noncomputable def quadGens (n : ℕ) : Finset (ℝ^n → ℝ) :=
  letI := Classical.decEq (ℝ^n → ℝ)
  {(fun _ : ℝ^n => (1 : ℝ))} ∪
  (Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => y i) ∪
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).image
    (fun p (y : ℝ^n) => y p.1 * y p.2)

private lemma card_upperTri_fin (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).card =
      (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    let S := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1 ≤ p.2)
    let S₁ := S.filter (fun p => p.2 = Fin.last k)
    let S₂ := S.filter (fun p => p.2 ≠ Fin.last k)
    have hcard : S.card = S₁.card + S₂.card := by
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
      have hunion : S₁ ∪ S₂ = S := by
        ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hS₁ : S₁.card = k + 1 := by
      have heq : S₁ = (Finset.univ : Finset (Fin (k + 1))).image (fun i => (i, Fin.last k)) := by
        ext ⟨a, b⟩
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨_, rfl⟩; exact ⟨a, rfl, rfl⟩
        · rintro ⟨i, rfl, rfl⟩; exact ⟨Fin.le_last i, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hS₂ : S₂.card = ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≤ p.2)).card := by
      let f : Fin k × Fin k → Fin (k + 1) × Fin (k + 1) := fun p => (p.1.castSucc, p.2.castSucc)
      have hfinj : Function.Injective f := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have h1 := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        exact Prod.ext (Fin.castSucc_injective k h1) (Fin.castSucc_injective k h2)
      have heq : S₂ = ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≤ p.2)).image f := by
        ext ⟨a, b⟩
        simp only [S₂, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f,
          Prod.mk.injEq]
        constructor
        · rintro ⟨hab, hb⟩
          have hb_lt : b.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
            (fun h => hb (Fin.ext h))
          have ha_lt : a.val < k := lt_of_le_of_lt hab hb_lt
          exact ⟨(⟨a.val, ha_lt⟩, ⟨b.val, hb_lt⟩), hab, Fin.ext rfl, Fin.ext rfl⟩
        · rintro ⟨⟨i, j⟩, hij, rfl, rfl⟩
          exact ⟨hij, Fin.castSucc_ne_last j⟩
      rw [heq, Finset.card_image_of_injective _ hfinj]
    have hchoose : (k + 1 + 1).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 :=
      Nat.choose_succ_succ (k + 1) 1
    rw [show ((Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1 ≤ p.2)).card =
      S.card from rfl, hcard, hS₁, hS₂, ih, hchoose, Nat.choose_one_right]

private lemma quadGens_card_le (n : ℕ) : (quadGens n).card ≤ (n + 2).choose 2 := by
  classical
  calc (quadGens n).card
      ≤ ({(fun _ : ℝ^n => (1 : ℝ))} ∪
          (Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => y i)).card +
        (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).image
          (fun p (y : ℝ^n) => y p.1 * y p.2)).card := Finset.card_union_le _ _
    _ ≤ ({(fun _ : ℝ^n => (1 : ℝ))} : Finset (ℝ^n → ℝ)).card +
        ((Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => y i)).card +
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).card := by
      have h1 := Finset.card_union_le ({(fun _ : ℝ^n => (1 : ℝ))} : Finset (ℝ^n → ℝ))
        ((Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => y i))
      have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2))
        (f := fun p (y : ℝ^n) => y p.1 * y p.2)
      omega
    _ ≤ 1 + n + (n + 1).choose 2 := by
      have h1 : ((Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => y i)).card ≤ n :=
        le_trans Finset.card_image_le (by simp)
      rw [Finset.card_singleton, card_upperTri_fin]
      omega
    _ = (n + 2).choose 2 := by
      have hchoose : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
        Nat.choose_succ_succ (n + 1) 1
      rw [hchoose, Nat.choose_one_right]
      omega

/-- Subspace of degree `≤ 2` polynomial functions on `ℝ^n`. -/
private noncomputable def quadSpace (n : ℕ) : Submodule ℝ (ℝ^n → ℝ) :=
  Submodule.span ℝ (quadGens n : Set (ℝ^n → ℝ))

private lemma finrank_quadSpace_le (n : ℕ) :
    Module.finrank ℝ (quadSpace n) ≤ (n + 2).choose 2 := by
  calc Module.finrank ℝ (quadSpace n)
      ≤ (quadGens n).card := finrank_span_finset_le_card (quadGens n)
    _ ≤ (n + 2).choose 2 := quadGens_card_le n

private lemma const_mem_quadSpace {n : ℕ} (c : ℝ) :
    (fun _ : ℝ^n => c) ∈ quadSpace n := by
  have h1 : (fun _ : ℝ^n => (1 : ℝ)) ∈ quadSpace n := by
    apply Submodule.subset_span
    simp [quadGens]
  have heq : (fun _ : ℝ^n => c) = c • (fun _ : ℝ^n => (1 : ℝ)) := by ext y; simp
  rw [heq]
  exact (quadSpace n).smul_mem c h1

private lemma coord_mem_quadSpace {n : ℕ} (i : Fin n) :
    (fun y : ℝ^n => y i) ∈ quadSpace n := by
  apply Submodule.subset_span
  simp only [quadGens, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

private lemma mul_coord_mem_quadSpace {n : ℕ} (i j : Fin n) :
    (fun y : ℝ^n => y i * y j) ∈ quadSpace n := by
  rcases le_total i j with hij | hji
  · apply Submodule.subset_span
    simp only [quadGens, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨(i, j), hij, rfl⟩
  · have heq : (fun y : ℝ^n => y i * y j) = (fun y : ℝ^n => y j * y i) := by
      ext y; ring
    rw [heq]
    apply Submodule.subset_span
    simp only [quadGens, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨(j, i), hji, rfl⟩

private lemma inner_mem_quadSpace {n : ℕ} (x : ℝ^n) :
    (fun y : ℝ^n => inner ℝ x y) ∈ quadSpace n := by
  have heq : (fun y : ℝ^n => inner ℝ x y) =
      ∑ i : Fin n, (x i) • (fun y : ℝ^n => y i) := by
    ext y
    rw [PiLp.inner_apply, Finset.sum_apply]
    congr 1; ext i; simp [mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => (quadSpace n).smul_mem _ (coord_mem_quadSpace i)

private lemma inner_sq_mem_quadSpace {n : ℕ} (x : ℝ^n) :
    (fun y : ℝ^n => (inner ℝ x y) ^ 2) ∈ quadSpace n := by
  have heq : (fun y : ℝ^n => (inner ℝ x y) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (x i * x j) • (fun y : ℝ^n => y i * y j) := by
    ext y
    rw [PiLp.inner_apply, sq, Finset.sum_mul_sum, Finset.sum_apply]
    congr 1; ext i
    rw [Finset.sum_apply]
    congr 1; ext j
    simp [RCLike.inner_apply]; ring
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    (quadSpace n).smul_mem _ (mul_coord_mem_quadSpace i j)

private lemma norm_sq_mem_quadSpace (n : ℕ) :
    (fun y : ℝ^n => ‖y‖ ^ 2) ∈ quadSpace n := by
  have heq : (fun y : ℝ^n => ‖y‖ ^ 2) = ∑ i : Fin n, (fun y : ℝ^n => y i * y i) := by
    ext y
    have h := euclidean_dist_sq y 0
    rw [dist_zero_right] at h
    rw [h, Finset.sum_apply]
    congr 1; ext i; simp [sq]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => mul_coord_mem_quadSpace i i

/-- Generating `Finset` for Blokhuis's space `span(quadGens n ∪ {‖y‖^2 y_i} ∪ {‖y‖^4})`. -/
private noncomputable def blokhuisGens (n : ℕ) : Finset (ℝ^n → ℝ) :=
  letI := Classical.decEq (ℝ^n → ℝ)
  quadGens n ∪
  (Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => ‖y‖ ^ 2 * y i) ∪
  {(fun y : ℝ^n => ‖y‖ ^ 4)}

private lemma blokhuisGens_card_le (n : ℕ) :
    (blokhuisGens n).card ≤ (n + 2).choose 2 + n + 1 := by
  classical
  calc (blokhuisGens n).card
      ≤ (quadGens n ∪ (Finset.univ : Finset (Fin n)).image
          (fun i (y : ℝ^n) => ‖y‖ ^ 2 * y i)).card +
        ({(fun y : ℝ^n => ‖y‖ ^ 4)} : Finset (ℝ^n → ℝ)).card := Finset.card_union_le _ _
    _ ≤ (quadGens n).card +
        ((Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => ‖y‖ ^ 2 * y i)).card + 1 := by
      have h1 := Finset.card_union_le (quadGens n)
        ((Finset.univ : Finset (Fin n)).image (fun i (y : ℝ^n) => ‖y‖ ^ 2 * y i))
      rw [Finset.card_singleton]; omega
    _ ≤ (n + 2).choose 2 + n + 1 := by
      have h1 := quadGens_card_le n
      have h2 : ((Finset.univ : Finset (Fin n)).image
          (fun i (y : ℝ^n) => ‖y‖ ^ 2 * y i)).card ≤ n :=
        le_trans Finset.card_image_le (by simp)
      omega

private noncomputable def blokhuisSpace (n : ℕ) : Submodule ℝ (ℝ^n → ℝ) :=
  Submodule.span ℝ (blokhuisGens n : Set (ℝ^n → ℝ))

private lemma finrank_blokhuisSpace_le (n : ℕ) :
    Module.finrank ℝ (blokhuisSpace n) ≤ (n + 2).choose 2 + n + 1 := by
  calc Module.finrank ℝ (blokhuisSpace n)
      ≤ (blokhuisGens n).card := finrank_span_finset_le_card (blokhuisGens n)
    _ ≤ (n + 2).choose 2 + n + 1 := blokhuisGens_card_le n

private lemma quadSpace_le_blokhuisSpace (n : ℕ) : quadSpace n ≤ blokhuisSpace n := by
  apply Submodule.span_mono
  intro f hf
  simp only [blokhuisGens, Finset.mem_coe, Finset.mem_union]
  exact Or.inl (Or.inl hf)

private lemma blokhuisPoly_mem (n : ℕ) (x : ℝ^n) (a b : ℝ) :
    (fun y : ℝ^n => (dist y x ^ 2 - a) * (dist y x ^ 2 - b)) ∈ blokhuisSpace n := by
  have h1 : (fun y : ℝ^n => ‖y‖ ^ 4) ∈ blokhuisSpace n := by
    apply Submodule.subset_span
    simp [blokhuisGens]
  have h2 : (fun y : ℝ^n => ‖y‖ ^ 2 * inner ℝ x y) ∈ blokhuisSpace n := by
    have heq : (fun y : ℝ^n => ‖y‖ ^ 2 * inner ℝ x y) =
        ∑ i : Fin n, (x i) • (fun y : ℝ^n => ‖y‖ ^ 2 * y i) := by
      ext y
      rw [PiLp.inner_apply, Finset.sum_apply, Finset.mul_sum]
      congr 1; ext i; simp [RCLike.inner_apply]; ring
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => (blokhuisSpace n).smul_mem _ ?_
    apply Submodule.subset_span
    simp only [blokhuisGens, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  set c₁ := ‖x‖ ^ 2 - a
  set c₂ := ‖x‖ ^ 2 - b
  have hexp : (fun y : ℝ^n => (dist y x ^ 2 - a) * (dist y x ^ 2 - b)) =
      (fun y : ℝ^n => ‖y‖ ^ 4) +
      (-4 : ℝ) • (fun y : ℝ^n => ‖y‖ ^ 2 * inner ℝ x y) +
      (4 : ℝ) • (fun y : ℝ^n => (inner ℝ x y) ^ 2) +
      (c₁ + c₂) • (fun y : ℝ^n => ‖y‖ ^ 2) +
      (-2 * (c₁ + c₂)) • (fun y : ℝ^n => inner ℝ x y) +
      (fun _ : ℝ^n => c₁ * c₂) := by
    ext y
    have hd : dist y x ^ 2 = ‖y‖ ^ 2 - 2 * inner ℝ x y + ‖x‖ ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, c₁, c₂]
    ring
  rw [hexp]
  have hle := quadSpace_le_blokhuisSpace n
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ h1 ((blokhuisSpace n).smul_mem _ h2))
          (hle ((quadSpace n).smul_mem _ (inner_sq_mem_quadSpace x))))
        (hle ((quadSpace n).smul_mem _ (norm_sq_mem_quadSpace n))))
      (hle ((quadSpace n).smul_mem _ (inner_mem_quadSpace x))))
    (hle (const_mem_quadSpace _))

/-- Blokhuis's 1984 polynomial-method upper bound for 2-distance sets in `ℝ^n`:
every 2-distance set `A ⊆ ℝ^n` has cardinality at most `C(n + 2, 2)`. -/
theorem two_dist_card_le {n : ℕ} (A : Finset (ℝ^n)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ^ 2 = a ∨ dist x y ^ 2 = b) :
    A.card ≤ (n + 2).choose 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : A.card ≤ 1 := by
      have := Finset.card_le_univ A
      simpa using this
    exact le_trans hsub (by decide)
  · let _ : FiniteDimensional ℝ (blokhuisSpace n) :=
      FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet (blokhuisGens n))
    let ι := A ⊕ Option (Fin n)
    let f : ι → blokhuisSpace n := Sum.elim
      (fun x => ⟨fun y => (dist y x.1 ^ 2 - a) * (dist y x.1 ^ 2 - b),
        blokhuisPoly_mem n x.1 a b⟩)
      (fun o => match o with
        | none => ⟨fun _ => (1 : ℝ), quadSpace_le_blokhuisSpace n (const_mem_quadSpace 1)⟩
        | some i => ⟨fun y => y i, quadSpace_le_blokhuisSpace n (coord_mem_quadSpace i)⟩)
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have heval : ∀ y : ℝ^n,
          (∑ x : A, g (Sum.inl x) * ((dist y x.1 ^ 2 - a) * (dist y x.1 ^ 2 - b))) +
          g (Sum.inr none) + ∑ i : Fin n, g (Sum.inr (some i)) * y i = 0 := by
        intro y
        have h0 := congrFun (congrArg Subtype.val hg) y
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        rw [Fintype.sum_sum_type, Fintype.sum_option] at h0
        simpa [f, add_assoc] using h0
      -- For any unit vector `v` (`‖v‖^2 = 1`), `t ↦ eval(t • v)` is a degree-4 polynomial in `t`
      -- vanishing identically, so its `t^4` and `t^3` coefficients vanish.
      have hcoeff : ∀ v : ℝ^n, ‖v‖ ^ 2 = 1 →
          (∑ x : A, g (Sum.inl x)) = 0 ∧
          (∑ x : A, g (Sum.inl x) * inner ℝ x.1 v) = 0 := by
        intro v hv
        set A₄ := ∑ x : A, g (Sum.inl x)
        set A₃ := -4 * ∑ x : A, g (Sum.inl x) * inner ℝ x.1 v
        set A₂ := ∑ x : A, g (Sum.inl x) *
          (4 * (inner ℝ x.1 v) ^ 2 + (‖x.1‖ ^ 2 - a) + (‖x.1‖ ^ 2 - b))
        set A₁ := (∑ x : A, g (Sum.inl x) *
          (-2 * ((‖x.1‖ ^ 2 - a) + (‖x.1‖ ^ 2 - b)) * inner ℝ x.1 v)) +
          ∑ i : Fin n, g (Sum.inr (some i)) * v i
        set A₀ := (∑ x : A, g (Sum.inl x) * ((‖x.1‖ ^ 2 - a) * (‖x.1‖ ^ 2 - b))) +
          g (Sum.inr none)
        have hpoly : ∀ t : ℝ, A₄ * t ^ 4 + A₃ * t ^ 3 + A₂ * t ^ 2 + A₁ * t + A₀ = 0 := by
          intro t
          have ht := heval (t • v)
          have hdist_tv : ∀ x : A,
              (dist (t • v) x.1 ^ 2 - a) * (dist (t • v) x.1 ^ 2 - b) =
                t ^ 4 + (-4 * inner ℝ x.1 v) * t ^ 3 +
                (4 * (inner ℝ x.1 v) ^ 2 + (‖x.1‖ ^ 2 - a) + (‖x.1‖ ^ 2 - b)) * t ^ 2 +
                (-2 * ((‖x.1‖ ^ 2 - a) + (‖x.1‖ ^ 2 - b)) * inner ℝ x.1 v) * t +
                ((‖x.1‖ ^ 2 - a) * (‖x.1‖ ^ 2 - b)) := by
            intro x
            have hd : dist (t • v) x.1 ^ 2 = t ^ 2 - 2 * t * inner ℝ x.1 v + ‖x.1‖ ^ 2 := by
              rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
                hv, mul_one, real_inner_comm, inner_smul_right]
              ring
            rw [hd]; ring
          have hlin : ∑ i : Fin n, g (Sum.inr (some i)) * (t • v) i =
              (∑ i : Fin n, g (Sum.inr (some i)) * v i) * t := by
            rw [Finset.sum_mul]
            congr 1; ext i; simp [PiLp.smul_apply]; ring
          have hA₃_eq : ∑ x : A, g (Sum.inl x) * (-4 * inner ℝ x.1 v) = A₃ := by
            dsimp only [A₃]; rw [Finset.mul_sum]; congr 1; ext x; ring
          have hsum : ∑ x : A, g (Sum.inl x) * ((dist (t • v) x.1 ^ 2 - a) * (dist (t • v) x.1 ^ 2 - b)) =
              A₄ * t ^ 4 + A₃ * t ^ 3 + A₂ * t ^ 2 +
              (∑ x : A, g (Sum.inl x) *
                (-2 * ((‖x.1‖ ^ 2 - a) + (‖x.1‖ ^ 2 - b)) * inner ℝ x.1 v)) * t +
              (∑ x : A, g (Sum.inl x) * ((‖x.1‖ ^ 2 - a) * (‖x.1‖ ^ 2 - b))) := by
            simp_rw [hdist_tv, mul_add, Finset.sum_add_distrib]
            have e1 : ∑ x : A, g (Sum.inl x) * t ^ 4 = A₄ * t ^ 4 := by
              rw [← Finset.sum_mul]
            have e2 : ∑ x : A, g (Sum.inl x) * ((-4 * inner ℝ x.1 v) * t ^ 3) = A₃ * t ^ 3 := by
              rw [← hA₃_eq, Finset.sum_mul]; congr 1; ext x; ring
            have e3 : ∑ x : A, g (Sum.inl x) *
                ((4 * inner ℝ x.1 v ^ 2 + (‖x.1‖ ^ 2 - a) + (‖x.1‖ ^ 2 - b)) * t ^ 2) = A₂ * t ^ 2 := by
              rw [Finset.sum_mul]; congr 1; ext x; ring
            rw [e1, e2, e3]
            congr 2
            rw [Finset.sum_mul]; congr 1; ext x; ring
          linarith
        have h0 := hpoly 0
        have h1 := hpoly 1
        have hm1 := hpoly (-1)
        have h2 := hpoly 2
        have hm2 := hpoly (-2)
        exact ⟨by linarith, by linarith⟩
      have hsum0 : ∑ x : A, g (Sum.inl x) = 0 :=
        (hcoeff (stdBasisVec ⟨0, hn⟩) (stdBasisVec_norm_sq ⟨0, hn⟩)).1
      have hsumj : ∀ j : Fin n, ∑ x : A, g (Sum.inl x) * x.1 j = 0 := by
        intro j
        have h := (hcoeff (stdBasisVec j) (stdBasisVec_norm_sq j)).2
        simpa [inner_stdBasisVec] using h
      -- Evaluate at each `x ∈ A` to relate `g (Sum.inl x)` to the linear form `P(x)`.
      have hPx : ∀ x : A,
          g (Sum.inl x) * (a * b) +
            (g (Sum.inr none) + ∑ i : Fin n, g (Sum.inr (some i)) * x.1 i) = 0 := by
        intro x
        have hx := heval x.1
        have hterm : ∑ y : A, g (Sum.inl y) * ((dist x.1 y.1 ^ 2 - a) * (dist x.1 y.1 ^ 2 - b)) =
            g (Sum.inl x) * (a * b) := by
          rw [Finset.sum_eq_single x]
          · rw [dist_self]; ring
          · intro y _ hyx
            have hne : x.1 ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
            rcases hdist x.1 x.2 y.1 y.2 hne with h | h <;> rw [h] <;> ring
          · intro hx'; exact (hx' (Finset.mem_univ x)).elim
        linarith
      have hsq_sum : (a * b) * ∑ x : A, g (Sum.inl x) ^ 2 = 0 := by
        have h1 : ∑ x : A, g (Sum.inl x) * (g (Sum.inl x) * (a * b) +
            (g (Sum.inr none) + ∑ i : Fin n, g (Sum.inr (some i)) * x.1 i)) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [hPx x, mul_zero]
        have h2 : ∑ x : A, g (Sum.inl x) *
            (g (Sum.inr none) + ∑ i : Fin n, g (Sum.inr (some i)) * x.1 i) = 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum0, zero_mul, zero_add]
          calc ∑ x : A, g (Sum.inl x) * ∑ i : Fin n, g (Sum.inr (some i)) * x.1 i
              = ∑ x : A, ∑ i : Fin n, g (Sum.inr (some i)) * (g (Sum.inl x) * x.1 i) := by
                congr 1; ext x; rw [Finset.mul_sum]; congr 1; ext i; ring
            _ = ∑ i : Fin n, ∑ x : A, g (Sum.inr (some i)) * (g (Sum.inl x) * x.1 i) :=
                Finset.sum_comm
            _ = ∑ i : Fin n, g (Sum.inr (some i)) * ∑ x : A, g (Sum.inl x) * x.1 i := by
                congr 1; ext i; rw [Finset.mul_sum]
            _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hsumj i, mul_zero]
        have h3 : ∑ x : A, g (Sum.inl x) * (g (Sum.inl x) * (a * b)) =
            (a * b) * ∑ x : A, g (Sum.inl x) ^ 2 := by
          rw [Finset.mul_sum]; congr 1; ext x; ring
        have h1' : (∑ x : A, g (Sum.inl x) * (g (Sum.inl x) * (a * b))) +
            (∑ x : A, g (Sum.inl x) *
              (g (Sum.inr none) + ∑ i : Fin n, g (Sum.inr (some i)) * x.1 i)) = 0 := by
          rw [← Finset.sum_add_distrib]
          convert h1 using 2 with x
          ring
        linarith
      have hc0 : ∀ x : A, g (Sum.inl x) = 0 := by
        have hsum_sq0 : ∑ x : A, g (Sum.inl x) ^ 2 = 0 :=
          (mul_eq_zero.mp hsq_sum).resolve_left (ne_of_gt (mul_pos ha hb))
        intro x
        have hle : g (Sum.inl x) ^ 2 ≤ ∑ y : A, g (Sum.inl y) ^ 2 :=
          Finset.single_le_sum (f := fun y : A => g (Sum.inl y) ^ 2)
            (fun y _ => sq_nonneg _) (Finset.mem_univ x)
        have h0 : g (Sum.inl x) ^ 2 = 0 := le_antisymm (hsum_sq0 ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp h0
      have hd0 : g (Sum.inr none) = 0 := by
        have h0 := heval 0
        simp only [hc0, zero_mul, Finset.sum_const_zero, zero_add, PiLp.zero_apply,
          mul_zero, add_zero] at h0
        exact h0
      have hdi : ∀ j : Fin n, g (Sum.inr (some j)) = 0 := by
        intro j
        have hj := heval (stdBasisVec j)
        simp only [hc0, zero_mul, Finset.sum_const_zero, zero_add, hd0] at hj
        have hterm : ∑ i : Fin n, g (Sum.inr (some i)) * stdBasisVec j i =
            g (Sum.inr (some j)) := by
          rw [Finset.sum_eq_single j]
          · simp [stdBasisVec_apply]
          · intro i _ hij; simp [stdBasisVec_apply, hij]
          · intro hj'; exact (hj' (Finset.mem_univ j)).elim
        linarith
      rintro (x | (_ | j))
      · exact hc0 x
      · exact hd0
      · exact hdi j
    have hcard := hli.fintype_card_le_finrank
    have hfin := finrank_blokhuisSpace_le n
    simp only [ι, Fintype.card_sum, Fintype.card_coe, Fintype.card_option, Fintype.card_fin] at hcard
    omega

/-- Spherical 2-distance set upper bound in `ℝ^n` (`n ≥ 1`):
every 2-distance set lying on a sphere in `ℝ^n` has cardinality at most `C(n + 2, 2) - 1`. -/
theorem spherical_two_dist_card_le {n : ℕ} (hn : 1 ≤ n) (A : Finset (ℝ^n))
    {c : ℝ^n} {R a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsph : ∀ x ∈ A, dist x c ^ 2 = R)
    (hdist : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ^ 2 = a ∨ dist x y ^ 2 = b) :
    A.card ≤ (n + 2).choose 2 - 1 := by
  by_cases hA1 : A.card ≤ 1
  · have hge : 2 ≤ (n + 2).choose 2 - 1 := by
      have : 3 ≤ (n + 2).choose 2 := by
        calc 3 = (1 + 2).choose 2 := by decide
          _ ≤ (n + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
      omega
    omega
  · push Not at hA1
    -- Translate `A` by `-c` so every point has `‖x‖^2 = R`.
    let A' : Finset (ℝ^n) := A.image (fun x => x - c)
    have hinj : Function.Injective (fun x : ℝ^n => x - c) := fun x y h => sub_left_inj.mp h
    have hA'_card : A'.card = A.card := Finset.card_image_of_injective A hinj
    have hA'_norm : ∀ x ∈ A', ‖x‖ ^ 2 = R := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [← dist_eq_norm]; exact hsph u hu
    have hA'_dist : ∀ x ∈ A', ∀ y ∈ A', x ≠ y → dist x y ^ 2 = a ∨ dist x y ^ 2 = b := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hxy (by rw [h])
      have hdeq : dist (u - c) (v - c) = dist u v := dist_sub_right u v c
      rw [hdeq]; exact hdist u hu v hv huv
    have hR_pos : 0 < R := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (hA'_card.symm ▸ hA1)
      have hxR := hA'_norm x hx
      have hyR := hA'_norm y hy
      by_contra hR
      push Not at hR
      have hx0 : ‖x‖ ^ 2 = 0 := le_antisymm (hxR.symm ▸ hR) (sq_nonneg _)
      have hy0 : ‖y‖ ^ 2 = 0 := le_antisymm (hyR.symm ▸ hR) (sq_nonneg _)
      exact hxy ((norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)).trans
        (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)).symm)
    let _ : FiniteDimensional ℝ (quadSpace n) :=
      FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet (quadGens n))
    have hg_mem : ∀ x : ℝ^n,
        (fun y : ℝ^n => (2 * R - 2 * inner ℝ x y - a) * (2 * R - 2 * inner ℝ x y - b)) ∈
          quadSpace n := by
      intro x
      set c₁ := 2 * R - a
      set c₂ := 2 * R - b
      have hexp : (fun y : ℝ^n => (2 * R - 2 * inner ℝ x y - a) * (2 * R - 2 * inner ℝ x y - b)) =
          (4 : ℝ) • (fun y : ℝ^n => (inner ℝ x y) ^ 2) +
          (-2 * (c₁ + c₂)) • (fun y : ℝ^n => inner ℝ x y) +
          (fun _ : ℝ^n => c₁ * c₂) := by
        ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c₁, c₂]; ring
      rw [hexp]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          ((quadSpace n).smul_mem _ (inner_sq_mem_quadSpace x))
          ((quadSpace n).smul_mem _ (inner_mem_quadSpace x)))
        (const_mem_quadSpace _)
    have hs_mem : (fun y : ℝ^n => ‖y‖ ^ 2 - R) ∈ quadSpace n := by
      have hexp : (fun y : ℝ^n => ‖y‖ ^ 2 - R) =
          (fun y : ℝ^n => ‖y‖ ^ 2) + (fun _ : ℝ^n => -R) := by
        ext y; simp [sub_eq_add_neg]
      rw [hexp]
      exact Submodule.add_mem _ (norm_sq_mem_quadSpace n) (const_mem_quadSpace (-R))
    let f : Option A' → quadSpace n
      | none => ⟨fun y => ‖y‖ ^ 2 - R, hs_mem⟩
      | some x => ⟨fun y => (2 * R - 2 * inner ℝ x.1 y - a) * (2 * R - 2 * inner ℝ x.1 y - b),
          hg_mem x.1⟩
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have heval : ∀ y : ℝ^n,
          g none * (‖y‖ ^ 2 - R) +
          ∑ x : A', g (some x) *
            ((2 * R - 2 * inner ℝ x.1 y - a) * (2 * R - 2 * inner ℝ x.1 y - b)) = 0 := by
        intro y
        have h0 := congrFun (congrArg Subtype.val hg) y
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        rw [Fintype.sum_option] at h0
        simpa [f] using h0
      have hc0 : ∀ x : A', g (some x) = 0 := by
        intro x
        have hx := heval x.1
        rw [hA'_norm x.1 x.2, sub_self, mul_zero, zero_add] at hx
        have hterm : ∑ y : A', g (some y) *
            ((2 * R - 2 * inner ℝ y.1 x.1 - a) * (2 * R - 2 * inner ℝ y.1 x.1 - b)) =
            g (some x) * (a * b) := by
          rw [Finset.sum_eq_single x]
          · rw [real_inner_self_eq_norm_sq, hA'_norm x.1 x.2]; ring
          · intro y _ hyx
            have hne : x.1 ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
            have hd : 2 * R - 2 * inner ℝ y.1 x.1 = dist x.1 y.1 ^ 2 := by
              rw [dist_eq_norm, norm_sub_sq_real, hA'_norm x.1 x.2, hA'_norm y.1 y.2,
                real_inner_comm]
              ring
            rw [hd]
            rcases hA'_dist x.1 x.2 y.1 y.2 hne with h | h <;> rw [h] <;> ring
          · intro hx'; exact (hx' (Finset.mem_univ x)).elim
        rw [hterm] at hx
        exact (mul_eq_zero.mp hx).resolve_right (ne_of_gt (mul_pos ha hb))
      have hnone : g none = 0 := by
        have h0 := heval 0
        simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero, norm_zero, zero_pow two_ne_zero,
          zero_sub] at h0
        have : g none * R = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hR_pos)
      rintro (_ | x)
      · exact hnone
      · exact hc0 x
    have hcard := hli.fintype_card_le_finrank
    have hfin := finrank_quadSpace_le n
    simp only [Fintype.card_option, Fintype.card_coe, hA'_card] at hcard
    omega

/-- Gallai's disconnected-pair lemma for rainbow-free edge colorings:
in any symmetric rainbow-free coloring of a finite set `A` with `|A| ≥ 2`, there exist two colors
`r, b` and a nonempty proper subset `B₁ ⊂ A` such that every edge crossing between `B₁` and
`A \ B₁` has color in `{r, b}`. -/
private lemma gallai_exists_cut {α β : Type*} [DecidableEq α] [DecidableEq β]
    (c : α → α → β)
    (hsym : ∀ x y, c x y = c y x) :
    ∀ n : ℕ, ∀ A : Finset α, A.card = n → 2 ≤ A.card →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
        c x y = c y z ∨ c y z = c z x ∨ c z x = c x y) →
      ∃ r b : β, ∃ B₁ : Finset α, B₁.Nonempty ∧ B₁ ⊂ A ∧
        ∀ x ∈ B₁, ∀ y ∈ A \ B₁, c x y = r ∨ c x y = b := by
  intro n
  classical
  induction n with
  | zero => intro A hcard h2; omega
  | succ m ih =>
    intro A hcard h2 hrf
    by_cases hm : m = 1
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      refine ⟨c x y, c x y, {x}, Finset.singleton_nonempty x, ?_, ?_⟩
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
        intro heq
        have : y ∈ ({x} : Finset α) := heq ▸ hy
        exact hxy (Finset.mem_singleton.mp this).symm
      · intro u hu v hv
        rw [Finset.mem_singleton] at hu; subst u
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hv
        have hA2 : A.card = 2 := by omega
        have hpair : ({x, y} : Finset α) = A := by
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          · rw [Finset.card_pair hxy, hA2]
        have hv' : v = y := by
          have := hv.1; rw [← hpair] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact this.resolve_left hv.2
        subst hv'; exact Or.inl rfl
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨v, hvA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      let A' : Finset α := A.erase v
      have hA'_card : A'.card = m := by rw [Finset.card_erase_of_mem hvA, hcard]; omega
      have hA'_rf : ∀ x ∈ A', ∀ y ∈ A', ∀ z ∈ A', x ≠ y → y ≠ z → x ≠ z →
          c x y = c y z ∨ c y z = c z x ∨ c z x = c x y :=
        fun x hx y hy z hz => hrf x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          z (Finset.mem_of_mem_erase hz)
      obtain ⟨r, b, B₀, hB₀_ne, hB₀_ssub, hB₀_cut⟩ := ih A' hA'_card (by omega) hA'_rf
      -- Define reachability in the complement graph `G_{≠ r, b}` on `A'`.
      let step : α → α → Prop := fun x y => x ∈ A' ∧ y ∈ A' ∧ x ≠ y ∧ c x y ≠ r ∧ c x y ≠ b
      let reach : α → α → Prop := Relation.ReflTransGen step
      have hreach_symm : ∀ {x y}, reach x y → reach y x := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih' =>
          have hst' : step _ _ := ⟨hst.2.1, hst.1, hst.2.2.1.symm,
            by rw [hsym]; exact hst.2.2.2.1, by rw [hsym]; exact hst.2.2.2.2⟩
          exact Relation.ReflTransGen.head hst' ih'
      -- Any two elements in different components of `G_{≠ r, b}[A']` have constant color along components.
      have hconst_reach : ∀ {x y z}, x ∈ A' → y ∈ A' → z ∈ A' →
          reach x y → ¬ reach x z → c x z = c y z := by
        intro x y z hx hy hz hxy hxz
        induction hxy with
        | refl => rfl
        | @tail u w hxu huw ih' =>
          have hxu_not_z : ¬ reach u z := fun huz => hxz (hxu.trans huz)
          have hwx_not_z : ¬ reach w z := fun hwz =>
            hxz (hxu.trans (Relation.ReflTransGen.single huw |>.trans hwz))
          have h1 : c x z = c u z := ih' huw.1
          have huz_rb : c u z = r ∨ c u z = b := by
            by_contra hnot
            push Not at hnot
            have hne : u ≠ z := fun h => hxu_not_z (h ▸ Relation.ReflTransGen.refl)
            exact hxu_not_z (Relation.ReflTransGen.single ⟨huw.1, hz, hne, hnot.1, hnot.2⟩)
          have hwz_rb : c w z = r ∨ c w z = b := by
            by_contra hnot
            push Not at hnot
            have hne : w ≠ z := fun h => hwx_not_z (h ▸ Relation.ReflTransGen.refl)
            exact hwx_not_z (Relation.ReflTransGen.single ⟨huw.2.1, hz, hne, hnot.1, hnot.2⟩)
          have huw_ne_uz : c u w ≠ c u z := by
            rcases huz_rb with h | h <;> rw [h]
            · exact huw.2.2.2.1
            · exact huw.2.2.2.2
          have huw_ne_wz : c u w ≠ c w z := by
            rcases hwz_rb with h | h <;> rw [h]
            · exact huw.2.2.2.1
            · exact huw.2.2.2.2
          have huz_ne : u ≠ z := fun h => hxu_not_z (h ▸ Relation.ReflTransGen.refl)
          have hwz_ne : w ≠ z := fun h => hwx_not_z (h ▸ Relation.ReflTransGen.refl)
          have htri := hA'_rf u huw.1 w huw.2.1 z hz huw.2.2.1 hwz_ne huz_ne
          rcases htri with h | h | h
          · exact (huw_ne_wz h).elim
          · exact h1.trans (by rw [hsym z u] at h; exact h.symm)
          · exact (huw_ne_uz (by rw [hsym z u] at h; exact h.symm)).elim
      -- `B₀` is a union of components, so `A'` has at least two components (`∃ x ∈ A', y ∈ A', ¬ reach x y`).
      have hnot_conn : ∀ x ∈ B₀, ∀ y ∈ A' \ B₀, ¬ reach x y := by
        intro x hx y hy hxy
        have : ∀ {u w}, reach u w → u ∈ B₀ → w ∈ B₀ := by
          intro u w huw hu
          induction huw with
          | refl => exact hu
          | @tail a d _ had iha =>
            by_contra hd
            have hd' : d ∈ A' \ B₀ := Finset.mem_sdiff.mpr ⟨had.2.1, hd⟩
            rcases hB₀_cut a iha d hd' with h | h
            · exact had.2.2.2.1 h
            · exact had.2.2.2.2 h
        exact (Finset.mem_sdiff.mp hy).2 (this hxy hx)
      have htwo_comp : ∀ x ∈ A', ∃ y ∈ A', ¬ reach x y := by
        intro x hx
        by_cases hxB : x ∈ B₀
        · obtain ⟨y, hy⟩ := Finset.sdiff_nonempty.mpr hB₀_ssub.not_subset
          exact ⟨y, (Finset.mem_sdiff.mp hy).1, hnot_conn x hxB y hy⟩
        · obtain ⟨y, hy⟩ := hB₀_ne
          exact ⟨y, hB₀_ssub.1 hy, fun h => hnot_conn y hy x (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
            (hreach_symm h)⟩
      -- Case 1: Some component of `A'` has NO edge from `v` outside `{r, b}`.
      by_cases hex : ∃ x₀ ∈ A', ∀ y ∈ A', reach x₀ y → c v y = r ∨ c v y = b
      · rcases hex with ⟨x₀, hx₀, hx₀_rb⟩
        let C : Finset α := A'.filter (fun y => reach x₀ y)
        refine ⟨r, b, C, ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, Relation.ReflTransGen.refl⟩⟩, ?_, ?_⟩
        · rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun y hy => Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1, ?_⟩
          intro heq
          have hvC : v ∈ C := heq ▸ hvA
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hvC).1).1 rfl
        · intro x hx y hy
          have hx' := Finset.mem_filter.mp hx
          have hy' := Finset.mem_sdiff.mp hy
          by_cases hyv : y = v
          · subst hyv; rw [hsym]; exact hx₀_rb x hx'.1 hx'.2
          · have hyA' : y ∈ A' := Finset.mem_erase.mpr ⟨hyv, hy'.1⟩
            have hny : ¬ reach x₀ y := fun h => hy'.2 (Finset.mem_filter.mpr ⟨hyA', h⟩)
            by_contra hnot
            push Not at hnot
            have hxy : x ≠ y := fun h => hny (h ▸ hx'.2)
            exact hny (hx'.2.trans (Relation.ReflTransGen.single ⟨hx'.1, hyA', hxy, hnot.1, hnot.2⟩))
      · -- Case 2: Every component of `A'` has an edge from `v` of color outside `{r, b}`.
        push Not at hex
        have hall_g : ∀ x ∈ A', ∃ u ∈ A', reach x u ∧ c v u ≠ r ∧ c v u ≠ b := by
          intro x hx
          obtain ⟨u, hu, hru, hnr, hnb⟩ := hex x hx
          exact ⟨u, hu, hru, hnr, hnb⟩
        -- All non-`{r, b}` edges from `v` to `A'` share a single color `g`.
        obtain ⟨x₀, hx₀⟩ := hB₀_ne
        have hx₀A' : x₀ ∈ A' := hB₀_ssub.1 hx₀
        obtain ⟨u₀, hu₀A', _, hu₀r, hu₀b⟩ := hall_g x₀ hx₀A'
        set g := c v u₀
        have hg_ne_r : g ≠ r := hu₀r
        have hg_ne_b : g ≠ b := hu₀b
        have hcomp_g : ∀ x ∈ A', ∀ y ∈ A', ¬ reach x y → c v x ≠ r → c v x ≠ b →
            c v y ≠ r → c v y ≠ b → c v x = c v y := by
          intro x hx y hy hxy hxr hxb hyr hyb
          have hxy_rb : c x y = r ∨ c x y = b := by
            by_contra hnot; push Not at hnot
            have hne : x ≠ y := fun h => hxy (h ▸ Relation.ReflTransGen.refl)
            exact hxy (Relation.ReflTransGen.single ⟨hx, hy, hne, hnot.1, hnot.2⟩)
          have hvx : v ≠ x := (Finset.mem_erase.mp hx).1.symm
          have hvy : v ≠ y := (Finset.mem_erase.mp hy).1.symm
          have hne : x ≠ y := fun h => hxy (h ▸ Relation.ReflTransGen.refl)
          have htri := hrf v hvA x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
            hvx hne hvy
          rcases htri with h | h | h
          · rcases hxy_rb with hc | hc <;> rw [hc] at h
            · exact (hxr h).elim
            · exact (hxb h).elim
          · rcases hxy_rb with hc | hc <;> rw [hc, hsym y v] at h
            · exact (hyr h.symm).elim
            · exact (hyb h.symm).elim
          · rw [hsym y v] at h; exact h.symm
        have hall_g_eq : ∀ w ∈ A', c v w ≠ r → c v w ≠ b → c v w = g := by
          intro w hw hwr hwb
          by_cases hrw : reach u₀ w
          · obtain ⟨z, hzA', hnz⟩ := htwo_comp u₀ hu₀A'
            obtain ⟨uz, huzA', hrz, huzr, huzb⟩ := hall_g z hzA'
            have hnu_uz : ¬ reach u₀ uz := fun h => hnz (h.trans (hreach_symm hrz))
            have hnw_uz : ¬ reach w uz := fun h => hnu_uz (hrw.trans h)
            exact (hcomp_g w hw uz huzA' hnw_uz hwr hwb huzr huzb).trans
              (hcomp_g u₀ hu₀A' uz huzA' hnu_uz hu₀r hu₀b huzr huzb).symm
          · exact hcomp_g w hw u₀ hu₀A' (fun h => hrw (hreach_symm h)) hwr hwb hu₀r hu₀b
        -- Now if `r ≠ b`, `v` cannot have BOTH an `r`-edge and a `b`-edge to `A'`.
        have hv_two : (∀ w ∈ A', c v w = g ∨ c v w = r) ∨ (∀ w ∈ A', c v w = g ∨ c v w = b) := by
          by_cases hrb_eq : r = b
          · left; intro w hw
            by_cases hwr : c v w = r
            · exact Or.inr hwr
            · exact Or.inl (hall_g_eq w hw hwr (hrb_eq ▸ hwr))
          · by_cases hb_ex : ∃ w₂ ∈ A', c v w₂ = b
            · right; intro w hw
              by_cases hwr : c v w = r
              · rcases hb_ex with ⟨w₂, hw₂, hb₂⟩
                have h1 : ∀ z ∈ A', ¬ reach w z → c w z = r := by
                  intro z hz hnz
                  obtain ⟨uz, huzA', hrz, huzr, huzb⟩ := hall_g z hz
                  have hguz : c v uz = g := hall_g_eq uz huzA' huzr huzb
                  have hnwuz : ¬ reach w uz := fun h => hnz (h.trans (hreach_symm hrz))
                  have hne : w ≠ uz := fun h => hnwuz (h ▸ Relation.ReflTransGen.refl)
                  have htri := hrf v hvA w (Finset.mem_of_mem_erase hw) uz
                    (Finset.mem_of_mem_erase huzA') (Finset.mem_erase.mp hw).1.symm hne
                    (Finset.mem_erase.mp huzA').1.symm
                  have hcz : c w uz = r := by
                    rcases htri with h | h | h
                    · exact (hwr.symm.trans h).symm
                    · rw [hsym uz v, hguz] at h
                      have hrb : c w uz = r ∨ c w uz = b := by
                        by_contra hnot; push Not at hnot
                        exact hnwuz (Relation.ReflTransGen.single ⟨hw, huzA', hne, hnot.1, hnot.2⟩)
                      rcases hrb with hc | hc <;> rw [hc] at h
                      · exact (hg_ne_r h.symm).elim
                      · exact (hg_ne_b h.symm).elim
                    · rw [hsym uz v, hguz, hwr] at h; exact (hg_ne_r h).elim
                  have hconst := hconst_reach huzA' hz hw (hreach_symm hrz)
                    (fun h => hnwuz (hreach_symm h))
                  rw [hsym w z, ← hconst, hsym uz w]
                  exact hcz
                have h2 : ∀ z ∈ A', ¬ reach w₂ z → c w₂ z = b := by
                  intro z hz hnz
                  obtain ⟨uz, huzA', hrz, huzr, huzb⟩ := hall_g z hz
                  have hguz : c v uz = g := hall_g_eq uz huzA' huzr huzb
                  have hnw₂uz : ¬ reach w₂ uz := fun h => hnz (h.trans (hreach_symm hrz))
                  have hne : w₂ ≠ uz := fun h => hnw₂uz (h ▸ Relation.ReflTransGen.refl)
                  have htri := hrf v hvA w₂ (Finset.mem_of_mem_erase hw₂) uz
                    (Finset.mem_of_mem_erase huzA') (Finset.mem_erase.mp hw₂).1.symm hne
                    (Finset.mem_erase.mp huzA').1.symm
                  have hcz : c w₂ uz = b := by
                    rcases htri with h | h | h
                    · exact (hb₂.symm.trans h).symm
                    · rw [hsym uz v, hguz] at h
                      have hrb : c w₂ uz = r ∨ c w₂ uz = b := by
                        by_contra hnot; push Not at hnot
                        exact hnw₂uz (Relation.ReflTransGen.single ⟨hw₂, huzA', hne, hnot.1, hnot.2⟩)
                      rcases hrb with hc | hc <;> rw [hc] at h
                      · exact (hg_ne_r h.symm).elim
                      · exact (hg_ne_b h.symm).elim
                    · rw [hsym uz v, hguz, hb₂] at h; exact (hg_ne_b h).elim
                  have hconst := hconst_reach huzA' hz hw₂ (hreach_symm hrz)
                    (fun h => hnw₂uz (hreach_symm h))
                  rw [hsym w₂ z, ← hconst, hsym uz w₂]
                  exact hcz
                exfalso
                by_cases h12 : reach w w₂
                · obtain ⟨z, hzA', hnz⟩ := htwo_comp w hw
                  have hnz2 : ¬ reach w₂ z := fun h => hnz (h12.trans h)
                  have heq := hconst_reach hw hw₂ hzA' h12 hnz
                  exact hrb_eq ((h1 z hzA' hnz).symm.trans (heq.trans (h2 z hzA' hnz2)))
                · exact hrb_eq ((h1 w₂ hw₂ h12).symm.trans
                    (by rw [hsym]; exact h2 w hw (fun h => h12 (hreach_symm h))))
              · by_cases hwb : c v w = b
                · exact Or.inr hwb
                · exact Or.inl (hall_g_eq w hw hwr hwb)
            · push Not at hb_ex
              left; intro w hw
              by_cases hwr : c v w = r
              · exact Or.inr hwr
              · exact Or.inl (hall_g_eq w hw hwr (hb_ex w hw))
        -- `{v}` is now a cut for `{g, r}` or `{g, b}`!
        have hv_ssub : ({v} : Finset α) ⊂ A := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.singleton_subset_iff.mpr hvA, ?_⟩
          intro heq
          have : A.card = 1 := by rw [← heq, Finset.card_singleton]
          omega
        rcases hv_two with hgr | hgb
        · refine ⟨g, r, {v}, Finset.singleton_nonempty v, hv_ssub, ?_⟩
          intro x hx y hy
          rw [Finset.mem_singleton] at hx; subst hx
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
          exact hgr y (Finset.mem_erase.mpr ⟨hy.2, hy.1⟩)
        · refine ⟨g, b, {v}, Finset.singleton_nonempty v, hv_ssub, ?_⟩
          intro x hx y hy
          rw [Finset.mem_singleton] at hx; subst hx
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
          exact hgb y (Finset.mem_erase.mpr ⟨hy.2, hy.1⟩)

/-- Every finite isosceles set `A` with `|A| ≥ 2` is either a 2-distance set or admits a proper
homogeneous subset `U` (`2 ≤ |U| < |A|`) such that every point `z ∈ A \ U` is equidistant from all
points of `U`. -/
private lemma isosceles_two_dist_or_homogeneous {n : ℕ} (A : Finset (ℝ^n))
    (hcard : 2 ≤ A.card)
    (hiso : Erdos503.Set.Triplewise (A : Set (ℝ^n)) (IsIsosceles · · ·)) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ^ 2 = a ∨ dist x y ^ 2 = b) ∨
    (∃ U : Finset (ℝ^n), U ⊆ A ∧ 2 ≤ U.card ∧ U.card < A.card ∧
      ∀ z ∈ A \ U, ∀ x ∈ U, ∀ y ∈ U, dist z x = dist z y) := by
  classical
  let c : ℝ^n → ℝ^n → ℝ := fun x y => dist x y ^ 2
  have hsym : ∀ x y, c x y = c y x := fun x y => by simp [c, dist_comm]
  have hrf : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z →
      c x y = c y z ∨ c y z = c z x ∨ c z x = c x y := by
    intro x hx y hy z hz hxy hyz hxz
    rcases hiso hx hy hz hxy hyz hxz with h | h | h
    · exact Or.inl (by simp [c, h])
    · exact Or.inr (Or.inl (by simp [c, h]))
    · exact Or.inr (Or.inr (by simp [c, h]))
  obtain ⟨r, b, B₁, hB₁_ne, hB₁_ssub, hB₁_cut⟩ := gallai_exists_cut c hsym A.card A rfl hcard hrf
  let step : ℝ^n → ℝ^n → Prop := fun x y => x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ c x y ≠ r ∧ c x y ≠ b
  let reach : ℝ^n → ℝ^n → Prop := Relation.ReflTransGen step
  have hreach_symm : ∀ {x y}, reach x y → reach y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih' =>
      exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, hst.2.2.1.symm,
        by rw [hsym]; exact hst.2.2.2.1, by rw [hsym]; exact hst.2.2.2.2⟩ ih'
  by_cases hstep : ∃ x y, step x y
  · rcases hstep with ⟨x₀, y₀, hst₀⟩
    let U : Finset (ℝ^n) := A.filter (fun z => reach x₀ z)
    right
    have hx₀U : x₀ ∈ U := Finset.mem_filter.mpr ⟨hst₀.1, Relation.ReflTransGen.refl⟩
    have hy₀U : y₀ ∈ U := Finset.mem_filter.mpr ⟨hst₀.2.1, Relation.ReflTransGen.single hst₀⟩
    have hU_sub : U ⊆ A := Finset.filter_subset _ _
    have hU_ge2 : 2 ≤ U.card := by
      have hsub : ({x₀, y₀} : Finset (ℝ^n)) ⊆ U := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hx₀U
        · exact hy₀U
      calc 2 = ({x₀, y₀} : Finset (ℝ^n)).card := (Finset.card_pair hst₀.2.2.1).symm
        _ ≤ U.card := Finset.card_le_card hsub
    have hU_lt : U.card < A.card := by
      have hnot_conn : ∀ u ∈ B₁, ∀ w ∈ A \ B₁, ¬ reach u w := by
        intro u hu w hw huw
        have : ∀ {p q}, reach p q → p ∈ B₁ → q ∈ B₁ := by
          intro p q hpq hp
          induction hpq with
          | refl => exact hp
          | @tail d e _ hde ihd =>
            by_contra he
            rcases hB₁_cut d ihd e (Finset.mem_sdiff.mpr ⟨hde.2.1, he⟩) with h | h
            · exact hde.2.2.2.1 h
            · exact hde.2.2.2.2 h
        exact (Finset.mem_sdiff.mp hw).2 (this huw hu)
      have hex_out : ∃ w ∈ A, w ∉ U := by
        by_cases hx₀B : x₀ ∈ B₁
        · obtain ⟨w, hw⟩ := Finset.sdiff_nonempty.mpr hB₁_ssub.not_subset
          exact ⟨w, (Finset.mem_sdiff.mp hw).1, fun hwU =>
            hnot_conn x₀ hx₀B w hw (Finset.mem_filter.mp hwU).2⟩
        · obtain ⟨w, hw⟩ := hB₁_ne
          exact ⟨w, hB₁_ssub.1 hw, fun hwU =>
            hnot_conn w hw x₀ (Finset.mem_sdiff.mpr ⟨hst₀.1, hx₀B⟩)
              (hreach_symm (Finset.mem_filter.mp hwU).2)⟩
      obtain ⟨w, hwA, hwU⟩ := hex_out
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun h => hwU (h ▸ hwA)⟩)
    refine ⟨U, hU_sub, hU_ge2, hU_lt, ?_⟩
    intro z hz x hx y hy
    have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
    have hnz : ¬ reach x₀ z := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzA, h⟩)
    have hconst : ∀ {u w}, u ∈ A → w ∈ A → reach u w → ¬ reach u z → c z u = c z w := by
      intro u w hu hw huw huz
      induction huw with
      | refl => rfl
      | @tail p q hup hpq ihp =>
        have hpz : ¬ reach p z := fun h => huz (hup.trans h)
        have hqz : ¬ reach q z := fun h =>
          huz (hup.trans (Relation.ReflTransGen.single hpq |>.trans h))
        have h1 : c z u = c z p := ihp hpq.1
        have hpz_ne : p ≠ z := fun h => hpz (h ▸ Relation.ReflTransGen.refl)
        have hqz_ne : q ≠ z := fun h => hqz (h ▸ Relation.ReflTransGen.refl)
        have hpz_rb : c p z = r ∨ c p z = b := by
          by_contra hnot; push Not at hnot
          exact hpz (Relation.ReflTransGen.single ⟨hpq.1, hzA, hpz_ne, hnot.1, hnot.2⟩)
        have hqz_rb : c q z = r ∨ c q z = b := by
          by_contra hnot; push Not at hnot
          exact hqz (Relation.ReflTransGen.single ⟨hpq.2.1, hzA, hqz_ne, hnot.1, hnot.2⟩)
        have htri := hrf p hpq.1 q hpq.2.1 z hzA hpq.2.2.1 hqz_ne hpz_ne
        rcases htri with h | h | h
        · rcases hqz_rb with hc | hc <;> rw [hc] at h
          · exact (hpq.2.2.2.1 h).elim
          · exact (hpq.2.2.2.2 h).elim
        · exact h1.trans (by rw [hsym q z] at h; exact h.symm)
        · rcases hpz_rb with hc | hc <;> rw [hsym z p, hc] at h
          · exact (hpq.2.2.2.1 h.symm).elim
          · exact (hpq.2.2.2.2 h.symm).elim
    have hzx := hconst hst₀.1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 hnz
    have hzy := hconst hst₀.1 (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2 hnz
    exact dist_eq_of_dist_sq_eq (hzx.symm.trans hzy)
  · -- No edge outside `{r, b}` exists in `A`, so `A` is a 2-distance set!
    push Not at hstep
    have hrb : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y ^ 2 = r ∨ dist x y ^ 2 = b := by
      intro x hx y hy hxy
      by_contra hnot; push Not at hnot
      exact hstep x y ⟨hx, hy, hxy, hnot.1, hnot.2⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hd_pos : 0 < dist x₀ y₀ ^ 2 := sq_pos_of_pos (dist_pos.mpr hne₀)
    let r' := if 0 < r then r else dist x₀ y₀ ^ 2
    let b' := if 0 < b then b else dist x₀ y₀ ^ 2
    have hr'_pos : 0 < r' := by dsimp [r']; split_ifs with h <;> assumption
    have hb'_pos : 0 < b' := by dsimp [b']; split_ifs with h <;> assumption
    left
    refine ⟨r', b', hr'_pos, hb'_pos, ?_⟩
    intro x hx y hy hxy
    have hpos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hxy)
    rcases hrb x hx y hy hxy with h | h
    · left; dsimp [r']; rw [h]; simp [h ▸ hpos]
    · right; dsimp [b']; rw [h]; simp [h ▸ hpos]

/-- Isometric transport of a finite subset `U ⊆ ℝ^n` whose difference vectors lie in a subspace
`V` of dimension `d` into `ℝ^d`, preserving sphericality when a center exists in `ℝ^n`. -/
private lemma exists_isometric_embed_subspace {n : ℕ} (U : Finset (ℝ^n))
    (u₀ : ℝ^n) (V : Submodule ℝ (ℝ^n)) (hUV : ∀ x ∈ U, x - u₀ ∈ V) :
    ∃ (U' : Finset (ℝ^(Module.finrank ℝ V))),
      U'.card = U.card ∧
      (Erdos503.Set.Triplewise (U : Set (ℝ^n)) (IsIsosceles · · ·) →
        Erdos503.Set.Triplewise (U' : Set (ℝ^(Module.finrank ℝ V))) (IsIsosceles · · ·)) ∧
      (∀ (c : ℝ^n) (R : ℝ), (∀ x ∈ U, dist x c ^ 2 = R) →
        ∃ (c' : ℝ^(Module.finrank ℝ V)) (R' : ℝ), ∀ x' ∈ U', dist x' c' ^ 2 = R') := by
  classical
  let d := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d) ℝ V := stdOrthonormalBasis ℝ V
  let Φ : V ≃ₗᵢ[ℝ] ℝ^d := b.repr
  let P : ℝ^n →L[ℝ] V := V.orthogonalProjectionOnto
  let f : ℝ^n → ℝ^d := fun x => Φ (P (x - u₀))
  have hf_dist : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) = dist x y := by
    intro x hx y hy
    have hmem : x - y ∈ V := by
      have : x - y = (x - u₀) - (y - u₀) := by abel
      rw [this]; exact V.sub_mem (hUV x hx) (hUV y hy)
    have hsub : (x - u₀) - (y - u₀) = x - y := by abel
    rw [dist_eq_norm, dist_eq_norm, ← map_sub Φ, Φ.norm_map, ← map_sub P, hsub,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - y, hmem⟩]
    rfl
  have hinj : Set.InjOn f (U : Set (ℝ^n)) := by
    intro x hx y hy hxy
    have hd : dist x y = 0 := by rw [← hf_dist x hx y hy, hxy, dist_self]
    exact dist_eq_zero.mp hd
  refine ⟨U.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro hiso a ha b hb e he hab hbe hae
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨z, hz, rfl⟩
    have hxy : x ≠ y := fun h => hab (congrArg f h)
    have hyz : y ≠ z := fun h => hbe (congrArg f h)
    have hxz : x ≠ z := fun h => hae (congrArg f h)
    have h := hiso hx hy hz hxy hyz hxz
    unfold IsIsosceles at h ⊢
    rw [hf_dist x hx y hy, hf_dist y hy z hz, hf_dist z hz x hx]
    exact h
  · intro c R hsph
    let c₀ : V := ∑ i : Fin d, (inner ℝ (b i : ℝ^n) (c - u₀)) • b i
    let c' : ℝ^d := Φ c₀
    let R' : ℝ := R - ‖(c - u₀) - (c₀ : ℝ^n)‖ ^ 2
    refine ⟨c', R', ?_⟩
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    have hxV : x - u₀ ∈ V := hUV x hx
    have hPx : (P (x - u₀) : ℝ^n) = x - u₀ := by
      have := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - u₀, hxV⟩
      exact congrArg Subtype.val this
    have hc₀_val : (c₀ : ℝ^n) = ∑ i : Fin d, (inner ℝ (b i : ℝ^n) (c - u₀)) • (b i : ℝ^n) := by
      simp [c₀]
    have horth_b : ∀ j : Fin d, inner ℝ (b j : ℝ^n) ((c - u₀) - (c₀ : ℝ^n)) = 0 := by
      intro j
      rw [inner_sub_right, hc₀_val, inner_sum]
      have hterm : ∑ i : Fin d, inner ℝ (b j : ℝ^n) ((inner ℝ (b i : ℝ^n) (c - u₀)) • (b i : ℝ^n)) =
          inner ℝ (b j : ℝ^n) (c - u₀) := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_right]
          have hjj : inner ℝ (b j : ℝ^n) (b j : ℝ^n) = 1 := by
            rw [real_inner_self_eq_norm_sq, show ‖(b j : ℝ^n)‖ = 1 from b.orthonormal.1 j, one_pow]
          rw [hjj, mul_one]
        · intro i _ hij
          rw [inner_smul_right]
          have hji : inner ℝ (b j : ℝ^n) (b i : ℝ^n) = 0 := b.orthonormal.2 hij.symm
          rw [hji, mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hterm, sub_self]
    have horth : inner ℝ ((x - u₀) - (c₀ : ℝ^n)) ((c - u₀) - (c₀ : ℝ^n)) = 0 := by
      let v : V := ⟨(x - u₀) - (c₀ : ℝ^n), V.sub_mem hxV c₀.2⟩
      have hv_repr : (v : ℝ^n) = ∑ j : Fin d, (inner ℝ (b j : ℝ^n) (v : ℝ^n)) • (b j : ℝ^n) := by
        have := b.sum_repr' v
        exact (congrArg Subtype.val this).symm.trans (by simp)
      change inner ℝ (v : ℝ^n) ((c - u₀) - (c₀ : ℝ^n)) = 0
      rw [hv_repr, sum_inner]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, horth_b j, mul_zero]
    have hpyth : ‖x - c‖ ^ 2 =
        ‖(x - u₀) - (c₀ : ℝ^n)‖ ^ 2 + ‖(c - u₀) - (c₀ : ℝ^n)‖ ^ 2 := by
      have heq : x - c = ((x - u₀) - (c₀ : ℝ^n)) - ((c - u₀) - (c₀ : ℝ^n)) := by abel
      rw [heq, norm_sub_sq_real, horth]; ring
    have hnorm : dist (f x) c' = ‖(x - u₀) - (c₀ : ℝ^n)‖ := by
      rw [dist_eq_norm, ← map_sub Φ, Φ.norm_map]
      change ‖(P (x - u₀) : ℝ^n) - (c₀ : ℝ^n)‖ = _
      rw [hPx]
    have hxc : ‖x - c‖ ^ 2 = R := by rw [← dist_eq_norm]; exact hsph x hx
    rw [hnorm]; linarith

/-- Arithmetic helper: `M(d) = C(d + 2, 2) - 1 = d * (d + 3) / 2` is superadditive:
`M(a) + M(b) ≤ M(a + b)` for all `a, b : ℕ`. -/
private lemma blokhuis_M_superadd (a b : ℕ) :
    ((a + 2).choose 2 - 1) + ((b + 2).choose 2 - 1) ≤ (a + b + 2).choose 2 - 1 := by
  have h : ∀ k : ℕ, 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    intro k
    have := Nat.choose_two_right (k + 2)
    have hdiv : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    have h2 : (k + 2) - 1 = k + 1 := by omega
    rw [h2] at this
    rw [this, Nat.mul_div_cancel' hdiv]
  have ha := h a
  have hb := h b
  have hab := h (a + b)
  have ha1 : 1 ≤ (a + 2).choose 2 := by
    have : 2 * (a + 2).choose 2 ≥ 2 := by nlinarith
    omega
  have hb1 : 1 ≤ (b + 2).choose 2 := by
    have : 2 * (b + 2).choose 2 ≥ 2 := by nlinarith
    omega
  have hab1 : 1 ≤ (a + b + 2).choose 2 := by
    have : 2 * (a + b + 2).choose 2 ≥ 2 := by nlinarith
    omega
  have ha2 : 2 * ((a + 2).choose 2 - 1) = a * (a + 3) := by zify [ha1] at ha ⊢; linarith
  have hb2 : 2 * ((b + 2).choose 2 - 1) = b * (b + 3) := by zify [hb1] at hb ⊢; linarith
  have hab2 : 2 * ((a + b + 2).choose 2 - 1) = (a + b) * (a + b + 3) := by
    zify [hab1] at hab ⊢; linarith
  nlinarith

/-- Blokhuis's 1984 universal upper bound for finite isosceles sets in `ℝ^n` (simultaneous
general bound `C(n + 2, 2)` and spherical bound `C(n + 2, 2) - 1` for `n ≥ 1`), proved by
strong induction on `(n, |A|)` combining Gallai's homogeneous-set decomposition with Blokhuis's
polynomial-method 2-distance bounds. -/
private lemma isosceles_finset_card_le_blokhuis :
    ∀ n : ℕ, ∀ m : ℕ, ∀ A : Finset (ℝ^n), A.card = m →
      Erdos503.Set.Triplewise (A : Set (ℝ^n)) (IsIsosceles · · ·) →
      A.card ≤ (n + 2).choose 2 ∧
      (1 ≤ n → (∃ c : ℝ^n, ∃ R : ℝ, ∀ x ∈ A, dist x c ^ 2 = R) →
        A.card ≤ (n + 2).choose 2 - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro A hcard hiso
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hsub : A.card ≤ 1 := by
          have := Finset.card_le_univ A
          simpa using this
        exact ⟨le_trans hsub (by decide), fun h1 _ => by omega⟩
      · by_cases hA1 : A.card ≤ 1
        · have hge3 : 3 ≤ (n + 2).choose 2 := by
            calc 3 = (1 + 2).choose 2 := by decide
              _ ≤ (n + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
          exact ⟨by omega, fun _ _ => by omega⟩
        · push Not at hA1
          rcases isosceles_two_dist_or_homogeneous A hA1 hiso with
            ⟨a, b, ha, hb, h2dist⟩ | ⟨U, hUA, hU2, hUlt, hUhom⟩
          · -- Case 1: `A` is a 2-distance set.
            refine ⟨two_dist_card_le A ha hb h2dist, ?_⟩
            rintro hn1 ⟨c, R, hsph⟩
            exact spherical_two_dist_card_le hn1 A ha hb hsph h2dist
          · -- Case 2: `A` has a proper homogeneous subset `U` (`2 ≤ |U| < |A|`).
            let T : Finset (ℝ^n) := A \ U
            have hT_ne : T.Nonempty := Finset.sdiff_nonempty.mpr
              (fun hsub => lt_irrefl A.card (lt_of_le_of_lt (Finset.card_le_card hsub) hUlt))
            have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
            have hcard_add : U.card + T.card = A.card := by
              have := Finset.card_sdiff_add_card_eq_card hUA
              change U.card + (A \ U).card = A.card
              omega
            obtain ⟨u₀, hu₀⟩ := hU_ne
            obtain ⟨t₀, ht₀⟩ := hT_ne
            let VU : Submodule ℝ (ℝ^n) := Submodule.span ℝ ((fun x => x - u₀) '' (U : Set (ℝ^n)))
            let VT : Submodule ℝ (ℝ^n) := Submodule.span ℝ ((fun y => y - t₀) '' (T : Set (ℝ^n)))
            have hUV : ∀ x ∈ U, x - u₀ ∈ VU := fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
            have hTV : ∀ y ∈ T, y - t₀ ∈ VT := fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩
            -- `VU ⊥ VT`: every `y ∈ T` is equidistant from all of `U`.
            have horth : VU ≤ VTᗮ := by
              rw [Submodule.span_le]
              rintro _ ⟨x, hx, rfl⟩
              change x - u₀ ∈ VTᗮ
              rw [Submodule.mem_orthogonal]
              intro w hw
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
              · rintro _ ⟨y, hy, rfl⟩
                have e1 : dist y x = dist y u₀ := hUhom y hy x hx u₀ hu₀
                have e2 : dist t₀ x = dist t₀ u₀ := hUhom t₀ ht₀ x hx u₀ hu₀
                exact inner_sub_eq_zero_of_equidist e1 e2
              · simp
              · intro p q _ _ hp hq; rw [inner_add_left, hp, hq, add_zero]
              · intro r p _ hp; rw [inner_smul_left, hp, mul_zero]
            have hdim_sum : Module.finrank ℝ VU + Module.finrank ℝ VT ≤ n := by
              have h1 := Submodule.finrank_add_finrank_orthogonal VT
              rw [finrank_euclideanSpace_fin] at h1
              have h2 : Module.finrank ℝ VU ≤ Module.finrank ℝ VTᗮ := Submodule.finrank_mono horth
              omega
            have hdU_pos : 1 ≤ Module.finrank ℝ VU := by
              obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hU2
              have hnz : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
              have hmem : x₁ - x₂ ∈ VU := by
                have : x₁ - x₂ = (x₁ - u₀) - (x₂ - u₀) := by abel
                rw [this]; exact VU.sub_mem (hUV x₁ hx₁) (hUV x₂ hx₂)
              have hne_bot : VU ≠ ⊥ := fun h => hnz (by rw [h] at hmem; exact hmem)
              exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
                ⟨⟨x₁ - x₂, hmem⟩, fun h => hnz (congrArg Subtype.val h)⟩)
            have hdU_le : Module.finrank ℝ VU ≤ n := by omega
            have hdT_lt : Module.finrank ℝ VT < n := by omega
            have hU_iso : Erdos503.Set.Triplewise (U : Set (ℝ^n)) (IsIsosceles · · ·) :=
              fun x hx y hy z hz => hiso (hUA hx) (hUA hy) (hUA hz)
            have hT_iso : Erdos503.Set.Triplewise (T : Set (ℝ^n)) (IsIsosceles · · ·) :=
              fun x hx y hy z hz =>
                hiso (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) (Finset.sdiff_subset hz)
            -- `U` is spherical around `t₀ ∈ T`!
            have hU_sph : ∀ x ∈ U, dist x t₀ ^ 2 = dist u₀ t₀ ^ 2 := by
              intro x hx
              rw [dist_comm x t₀, dist_comm u₀ t₀, hUhom t₀ ht₀ x hx u₀ hu₀]
            -- Embed `U` into `ℝ^(dU)` and `T` into `ℝ^(dT)`.
            obtain ⟨U', hU'_card, hU'_iso, hU'_sph⟩ := exists_isometric_embed_subspace U u₀ VU hUV
            obtain ⟨T', hT'_card, hT'_iso, hT'_sph⟩ := exists_isometric_embed_subspace T t₀ VT hTV
            -- Bound `U.card ≤ M(dU)`: either `dU < n` (use `ihn`) or `dU = n` (use `ihm` since `U.card < m`).
            have hU_bound : U.card ≤ (Module.finrank ℝ VU + 2).choose 2 - 1 := by
              by_cases hdU_lt : Module.finrank ℝ VU < n
              · obtain ⟨c', R', hsph'⟩ := hU'_sph t₀ (dist u₀ t₀ ^ 2) hU_sph
                rw [← hU'_card]
                exact (ihn (Module.finrank ℝ VU) hdU_lt U'.card U' rfl (hU'_iso hU_iso)).2
                  hdU_pos ⟨c', R', hsph'⟩
              · have hdU_eq : Module.finrank ℝ VU = n := by omega
                rw [hdU_eq]
                exact (ihm U.card (by omega) U rfl hU_iso).2
                  hn_pos ⟨t₀, dist u₀ t₀ ^ 2, hU_sph⟩
            -- Bound `T.card ≤ C(dT + 2, 2)` via `ihn` (since `dT < n`).
            have hT_bound : T.card ≤ (Module.finrank ℝ VT + 2).choose 2 := by
              rw [← hT'_card]
              exact (ihn (Module.finrank ℝ VT) hdT_lt T'.card T' rfl (hT'_iso hT_iso)).1
            have hgen : A.card ≤ (n + 2).choose 2 := by
              have hsup := blokhuis_M_superadd (Module.finrank ℝ VU) (Module.finrank ℝ VT)
              have hmono : (Module.finrank ℝ VU + Module.finrank ℝ VT + 2).choose 2 ≤ (n + 2).choose 2 :=
                Nat.choose_le_choose 2 (by omega)
              have hT1 : 1 ≤ (Module.finrank ℝ VT + 2).choose 2 := by
                have := Nat.choose_pos (show 2 ≤ Module.finrank ℝ VT + 2 by omega)
                omega
              have hN1 : 1 ≤ (n + 2).choose 2 := by
                have := Nat.choose_pos (show 2 ≤ n + 2 by omega)
                omega
              omega
            refine ⟨hgen, ?_⟩
            rintro hn1 ⟨c, R, hsph⟩
            by_cases hT2 : 2 ≤ T.card
            · -- `T` has ≥ 2 points, so `1 ≤ dT < n` and `T` is spherical in `ℝ^(dT)`!
              have hdT_pos : 1 ≤ Module.finrank ℝ VT := by
                obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp hT2
                have hnz : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
                have hmem : y₁ - y₂ ∈ VT := by
                  have : y₁ - y₂ = (y₁ - t₀) - (y₂ - t₀) := by abel
                  rw [this]; exact VT.sub_mem (hTV y₁ hy₁) (hTV y₂ hy₂)
                have hne_bot : VT ≠ ⊥ := fun h => hnz (by rw [h] at hmem; exact hmem)
                exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr
                  ⟨⟨y₁ - y₂, hmem⟩, fun h => hnz (congrArg Subtype.val h)⟩)
              obtain ⟨cT, RT, hsphT⟩ := hT'_sph c R (fun y hy => hsph y (Finset.sdiff_subset hy))
              have hT_sph_bound : T.card ≤ (Module.finrank ℝ VT + 2).choose 2 - 1 := by
                rw [← hT'_card]
                exact (ihn (Module.finrank ℝ VT) hdT_lt T'.card T' rfl (hT'_iso hT_iso)).2
                  hdT_pos ⟨cT, RT, hsphT⟩
              have hsup := blokhuis_M_superadd (Module.finrank ℝ VU) (Module.finrank ℝ VT)
              have hmono : (Module.finrank ℝ VU + Module.finrank ℝ VT + 2).choose 2 ≤ (n + 2).choose 2 :=
                Nat.choose_le_choose 2 (by omega)
              omega
            · -- `T = {t₀}` is a singleton: since `A` is spherical around `c` with `|A| ≥ 2`, `t₀ ≠ c`
              -- and `VU ⊥ (t₀ - c)`, forcing `dU ≤ n - 1`!
              have hT1 : T.card = 1 := by
                have := Finset.card_pos.mpr ⟨t₀, ht₀⟩
                omega
              have ht₀_ne_c : t₀ ≠ c := by
                intro heq
                subst heq
                have hR0 : R = 0 := by
                  have := hsph t₀ (Finset.sdiff_subset ht₀)
                  rw [dist_self] at this; linarith
                obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hU2
                have h1 : dist x₁ t₀ ^ 2 = 0 := hR0 ▸ hsph x₁ (hUA hx₁)
                have h2 : dist x₂ t₀ ^ 2 = 0 := hR0 ▸ hsph x₂ (hUA hx₂)
                exact hne ((dist_eq_zero.mp (sq_eq_zero_iff.mp h1)).trans
                  (dist_eq_zero.mp (sq_eq_zero_iff.mp h2)).symm)
              have hVU_orth_tc : VU ≤ (Submodule.span ℝ ({t₀ - c} : Set (ℝ^n)))ᗮ := by
                rw [Submodule.span_le]
                rintro _ ⟨x, hx, rfl⟩
                change x - u₀ ∈ (Submodule.span ℝ ({t₀ - c} : Set (ℝ^n)))ᗮ
                rw [Submodule.mem_orthogonal]
                intro w hw
                rw [Submodule.mem_span_singleton] at hw
                rcases hw with ⟨α, rfl⟩
                rw [inner_smul_left]
                have h1 : dist t₀ x = dist t₀ u₀ := hUhom t₀ ht₀ x hx u₀ hu₀
                have h2 : dist c x = dist c u₀ := by
                  apply dist_eq_of_dist_sq_eq
                  rw [dist_comm c x, dist_comm c u₀, hsph x (hUA hx), hsph u₀ (hUA hu₀)]
                have horth_tc := inner_sub_eq_zero_of_equidist h1 h2
                rw [horth_tc, mul_zero]
              have hdU_le_pred : Module.finrank ℝ VU ≤ n - 1 := by
                have hL : Module.finrank ℝ (Submodule.span ℝ ({t₀ - c} : Set (ℝ^n))) = 1 :=
                  finrank_span_singleton (sub_ne_zero.mpr ht₀_ne_c)
                have hadd := Submodule.finrank_add_finrank_orthogonal
                  (Submodule.span ℝ ({t₀ - c} : Set (ℝ^n)))
                rw [finrank_euclideanSpace_fin, hL] at hadd
                have hmono := Submodule.finrank_mono hVU_orth_tc
                omega
              have hmono : (Module.finrank ℝ VU + 2).choose 2 ≤ ((n - 1) + 2).choose 2 :=
                Nat.choose_le_choose 2 (by omega)
              have hstep_choose : ((n - 1) + 2).choose 2 + 1 ≤ (n + 2).choose 2 := by
                have hn_eq : (n - 1) + 2 = n + 1 := by omega
                have hchoose : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
                  Nat.choose_succ_succ (n + 1) 1
                rw [hn_eq, hchoose, Nat.choose_one_right]
                omega
              omega

end BlokhuisUpper

/-- Blokhuis's 1984 universal polynomial-method upper bound for all isosceles sets in `ℝ^n`:
every isosceles set `A ⊆ ℝ^n` is finite and satisfies `A.ncard ≤ C(n + 2, 2)`. -/
theorem blokhuis_upper_bound (n : ℕ) (A : Set (ℝ^n)) (hA : Erdos503.Set.IsIsosceles A) :
    A.Finite ∧ A.ncard ≤ (n + 2).choose 2 := by
  have hfin : A.Finite := (isosceles_ncard_le n A hA).1
  refine ⟨hfin, ?_⟩
  let F : Finset (ℝ^n) := hfin.toFinset
  have hF_coe : (F : Set (ℝ^n)) = A := hfin.coe_toFinset
  have hF_card : A.ncard = F.card := by
    rw [← hF_coe, Set.ncard_coe_finset]
  rw [hF_card]
  exact (isosceles_finset_card_le_blokhuis n F.card F rfl (hF_coe.symm ▸ hA.2)).1

/-- Blokhuis's upper bound on `iso(n)`: `iso(n) ≤ C(n + 2, 2)` for every `n : ℕ`. -/
theorem erdos_503.variants.blokhuis_upper (n : ℕ) :
    sSup {(A.ncard) | (A : Set (ℝ^n)) (_hA : Erdos503.Set.IsIsosceles A)} ≤ (n + 2).choose 2 := by
  apply csSup_le
  · obtain ⟨A, hA, _⟩ := simplex_midpoints_plus_centroid_isosceles n
    exact ⟨A.ncard, ⟨A, hA, rfl⟩⟩
  · rintro m ⟨A, hA, rfl⟩
    exact (blokhuis_upper_bound n A hA).2

/-- Closed exact value in `ℝ^6`: `iso(6) = 28` (Schläfli `2_{21}` + center matches Blokhuis's
`C(8, 2) = 28` upper bound). -/
theorem erdos_503.variants.R6_exact :
    sSup {(A.ncard) | (A : Set (ℝ^6)) (_hA : Erdos503.Set.IsIsosceles A)} = 28 :=
  le_antisymm (erdos_503.variants.blokhuis_upper 6) erdos_503.variants.R6_lower

/-- Closed exact value in `ℝ^8`: `iso(8) = 45` (Lisoněk's 45-point rational 2-distance set
matches Blokhuis's `C(10, 2) = 45` upper bound). -/
theorem erdos_503.variants.R8_exact :
    sSup {(A.ncard) | (A : Set (ℝ^8)) (_hA : Erdos503.Set.IsIsosceles A)} = 45 :=
  le_antisymm (erdos_503.variants.blokhuis_upper 8) erdos_503.variants.R8_lower

end Erdos503
