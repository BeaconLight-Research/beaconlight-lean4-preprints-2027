/-
Erdős Problem 503: Isosceles Sets in Euclidean Space
Kernel-verified in Lean 4.35.0 with Mathlib (complete proofs, kernel-checked, standard axioms only).

Self-contained formalization defining local copies of `Set.IsIsosceles` and `ℝ^n` (without importing
`FormalConjecturesUtil`). Note: upstream `google-deepmind/formal-conjectures` removed `sSup` from
`erdos_503.variants.lower_bound` on 2026-11-01 (PR #6951) in favor of an existential statement;
this module proves both the existential witnesses (`simplex_midpoints_isosceles`,
`simplex_midpoints_plus_centroid_isosceles`, `exists_isosceles_R6_28`, `exists_isosceles_R8_45`)
and the pre-PR-#6951 `sSup` lower bounds (enabled unconditionally by `isosceles_ncard_le`, which
proves `A.Finite ∧ A.ncard ≤ 2 * ((n + 1) ^ 2 + 1) ^ (n + 1)`, and `isosceles_bddAbove`):
- General lower bounds: `C(n+1, 2)` and `C(n+1, 2) + 1` (simplex edge midpoints + centroid)
- Exact `R8` lower bound `45` (Lisoněk's purely rational 45-point 2-distance set in `ℚ^9`,
    matching Blokhuis's tight `Nat.choose 10 2 = 45` upper bound)
- Exact `R6` lower bound `28` (Schläfli `2_{21}` 27-point spherical 2-distance set + center,
    matching Blokhuis's tight `Nat.choose 8 2 = 28` upper bound)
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
      rw [this, Finset.card_singleton, if_pos hm]
    · have : (Finset.univ.filter fun k : Fin 9 => k ∈ s ∧ k = m) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hks hkm; exact hm (hkm ▸ hks)
      rw [this, Finset.card_empty, if_neg hm]
  rw [hcm]
  by_cases hm : m ∈ s
  · right; rw [if_pos hm]; norm_num
  · left; rw [if_neg hm]; norm_num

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
  rw [schlafliV_castSucc, schlafliV_castSucc, if_pos rfl] at hm
  by_contra hne
  have hmne : m₁ ≠ m₂ := fun heq => hne (by rw [heq])
  rw [if_neg hmne] at hm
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
    · left; rw [if_pos hσ]; norm_num
    · right; rw [if_neg hσ]; norm_num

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
      rw [this, Finset.card_singleton, if_pos hm]
    · have : (Finset.univ.filter fun k : Fin 6 => k ∈ s ∧ k = m) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hks hkm; exact hm (hkm ▸ hks)
      rw [this, Finset.card_empty, if_neg hm]
  rw [hcm]
  by_cases hm : m ∈ s
  · right; rw [if_pos hm]; norm_num
  · left; rw [if_neg hm]; norm_num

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

end Erdos503
