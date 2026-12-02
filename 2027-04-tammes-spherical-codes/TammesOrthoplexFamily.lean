import Mathlib

/-! Exact arithmetic for the rotated orthoplex antiprism family on the
sphere of dimension `m`, with `4*m` vertices and row weight `s`. -/
namespace TammesOrthoplexFamily

/-- The conference and Hadamard collapse cases give the cube and 5-demicube. -/
theorem tight_frame_collapse_only_cube_or_demicube (m s : Nat) (hm : 2 ≤ m)
    (hs : s = m - 1 ∨ s = m) :
    m^2 = 4*s ↔ (m, s) = (2, 1) ∨ (m, s) = (4, 4) := by
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    have hsm : s ≤ m := by omega
    have bound : m ≤ 4 := by
      by_contra! hlarge
      have hlt : 4*m < m*m := Nat.mul_lt_mul_of_pos_right hlarge (by omega)
      rw [pow_two] at h
      omega
    interval_cases m <;> rcases hs with rfl | rfl <;> norm_num at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The family equation has leading coefficient `c = 4*s - 1`. -/
def quadratic (c t : K) : K := c*t^2 + 2*t - 1

theorem quadratic_strictMonoOn {c : K} (hc : 0 ≤ c) :
    StrictMonoOn (quadratic c) (Set.Ici 0) := by
  intro x hx y _hy hxy
  change 0 ≤ x at hx
  have hs := mul_self_le_mul_self hx hxy.le
  unfold quadratic
  rw [pow_two, pow_two]
  linarith only [mul_le_mul_of_nonneg_left hs hc, hxy]

private theorem positive_root_iff {c r t : K} (hc : 0 ≤ c) (hr : 0 < r)
    (hz : quadratic c r = 0) :
    (0 < t ∧ quadratic c t = 0) ↔ t = r := by
  constructor
  · rintro ⟨ht, h⟩
    exact (quadratic_strictMonoOn hc).injOn ht.le hr.le (h.trans hz.symm)
  · rintro rfl
    exact ⟨hr, hz⟩

theorem s4_positive_root (t : K) :
    (0 < t ∧ quadratic 15 t = 0) ↔ t = 1/5 :=
  positive_root_iff (by norm_num) (by norm_num) (by norm_num [quadratic])

theorem s10_positive_root (t : K) :
    (0 < t ∧ quadratic 35 t = 0) ↔ t = 1/7 :=
  positive_root_iff (by norm_num) (by norm_num) (by norm_num [quadratic])

private theorem isolate {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : quadratic c a < 0) (hu : 0 < quadratic c b) :
    ∃! t : ℝ, t ∈ Set.Ioo a b ∧ quadratic c t = 0 := by
  have cont : Continuous (quadratic c) := by unfold quadratic; fun_prop
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (quadratic c a) (quadratic c b) from ⟨hl.le, hu.le⟩)
  have hat : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hl.ne hz)
  have htb : t < b := lt_of_le_of_ne ht.2 (by rintro rfl; exact hu.ne' hz)
  refine ⟨t, ⟨⟨hat, htb⟩, hz⟩, ?_⟩
  intro y hy
  exact (quadratic_strictMonoOn hc).injOn (ha.trans hy.1.1.le) (ha.trans ht.1)
    (hy.2.trans hz.symm)

theorem s6_isolated_root :
    ∃! t : ℝ, t ∈ Set.Ioo (182743/1000000) (182744/1000000) ∧ quadratic 19 t = 0 := by
  apply isolate <;> norm_num [quadratic]

theorem s8_isolated_root :
    ∃! t : ℝ, t ∈ Set.Ioo (150221/1000000) (150222/1000000) ∧ quadratic 31 t = 0 := by
  apply isolate <;> norm_num [quadratic]

/-- Each vertex has two same-layer neighbors per other axis and one
opposite-layer neighbor per nonzero matrix entry in its row. -/
def contactDegree (m s : Nat) : Nat := 2*m - 2 + s

/-- Counting contacts from all vertices counts each edge twice. -/
def edgeCount (m s : Nat) : Nat := 2*m * contactDegree m s

theorem s4_contacts : contactDegree 4 4 = 10 ∧ edgeCount 4 4 = 80 := by
  norm_num [contactDegree, edgeCount]

theorem s6_contacts : contactDegree 6 5 = 15 ∧ edgeCount 6 5 = 180 := by
  norm_num [contactDegree, edgeCount]

theorem s8_contacts : contactDegree 8 8 = 22 ∧ edgeCount 8 8 = 352 := by
  norm_num [contactDegree, edgeCount]

theorem s10_contacts : contactDegree 10 9 = 27 ∧ edgeCount 10 9 = 540 := by
  norm_num [contactDegree, edgeCount]

theorem s12_contacts : contactDegree 12 12 = 34 ∧ edgeCount 12 12 = 816 := by
  norm_num [contactDegree, edgeCount]

theorem s14_contacts : contactDegree 14 13 = 39 ∧ edgeCount 14 13 = 1092 := by
  norm_num [contactDegree, edgeCount]

end TammesOrthoplexFamily
