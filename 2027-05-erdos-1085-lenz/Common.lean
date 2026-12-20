import Mathlib

/-!
# Erdős Problem 1085: Shared Definitions and Helper Lemmas

Shared definitions (`ℝ^d`, `unitDistNum`, `f`) and elementary metric/Finset helper lemmas
imported by both `Erdos1085Lenz.lean` and `Erdos1085LowerD2.lean`.
-/

open scoped EuclideanGeometry Finset

namespace Erdos1085

/-- Exact notation from `FormalConjecturesForMathlib/Geometry/Euclidean.lean`. -/
scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- Exact definition from `FormalConjecturesForMathlib/Geometry/Metric.lean`.
The number of unordered pairs of points of a finite set `s` in a metric space
that are distance `1` apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

/-- Exact definition from `FormalConjectures/ErdosProblems/1085.lean`.
The maximal number of pairs of points at distance `1` in an `n`-point subset of `ℝ^d`. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n), unitDistNum s

lemma unitDistNum_le_card_sym2 {X : Type*} [MetricSpace X] (s : Finset X) :
    unitDistNum s ≤ (s.card + 1).choose 2 := by
  unfold unitDistNum
  calc
    #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1} ≤ s.sym2.card := Finset.card_filter_le _ _
    _ = (s.card + 1).choose 2 := Finset.card_sym2 s

lemma unitDistNum_le_f {d n : ℕ} (s : Finset (ℝ^ d)) (hs : s.card = n) :
    unitDistNum s ≤ f d n := by
  unfold f
  have hbdd : BddAbove (Set.range fun t : Finset (ℝ^ d) => ⨆ (_ : t.card = n), unitDistNum t) := by
    refine ⟨(n + 1).choose 2, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    by_cases ht : t.card = n
    · rw [ciSup_pos ht]
      simpa [ht] using unitDistNum_le_card_sym2 t
    · rw [ciSup_neg ht, csSup_empty]
      exact Nat.zero_le _
  have hle : (⨆ (_ : s.card = n), unitDistNum s) ≤
      ⨆ (t : Finset (ℝ^ d)) (_ : t.card = n), unitDistNum t :=
    le_ciSup hbdd s
  rwa [ciSup_pos hs] at hle

lemma sym2_out_dist {X : Type*} [MetricSpace X] (x y : X) :
    dist (s(x, y)).out.1 (s(x, y)).out.2 = dist x y := by
  have h : s((s(x, y)).out.1, (s(x, y)).out.2) = s(x, y) := Quot.out_eq s(x, y)
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

end Erdos1085
