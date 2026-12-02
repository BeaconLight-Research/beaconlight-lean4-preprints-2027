import Mathlib

/-! Exact Tammes certificate arithmetic. The field parameter allows the same
rational polynomial identities to be evaluated at rational or real arguments. -/
namespace TammesExactCerts

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def P0 (_x : K) : K := 1
def P1 (x : K) : K := x
def P2 (d x : K) : K := (d * x^2 - 1) / (d - 1)
def P3 (d x : K) : K := ((d + 2) * x^3 - 3*x) / (d - 1)

namespace D5

theorem normalized :
    P0 (1 : K) = 1 ∧ P1 (1 : K) = 1 ∧
    P2 5 (1 : K) = 1 ∧ P3 5 (1 : K) = 1 := by
  norm_num [P0, P1, P2, P3]

def F (x : K) : K := (x - 1/5) * (x + 3/5)^2

theorem expansion (x : K) :
    F x = (16/125) * P0 x + (96/175) * P1 x +
      (4/5) * P2 5 x + (4/7) * P3 5 x := by
  unfold F P0 P1 P2 P3
  ring

theorem positive :
    0 < (16/125 : K) ∧ 0 < (96/175 : K) ∧ 0 < (4/5 : K) ∧ 0 < (4/7 : K) := by
  norm_num

theorem nonpos (x : K) (hx : x ≤ 1/5) : F x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)

theorem ratio : F (1 : K) / (16/125) = 16 := by
  norm_num [F]

end D5

namespace D6

theorem normalized :
    P0 (1 : K) = 1 ∧ P1 (1 : K) = 1 ∧
    P2 6 (1 : K) = 1 ∧ P3 6 (1 : K) = 1 := by
  norm_num [P0, P1, P2, P3]

def F (x : K) : K := (x - 1/4) * (x + 1/2)^2

theorem expansion (x : K) :
    F x = (1/16) * P0 x + (3/8) * P1 x +
      (5/8) * P2 6 x + (5/8) * P3 6 x := by
  unfold F P0 P1 P2 P3
  ring

theorem positive :
    0 < (1/16 : K) ∧ 0 < (3/8 : K) ∧ 0 < (5/8 : K) ∧ 0 < (5/8 : K) := by
  norm_num

theorem nonpos (x : K) (hx : x ≤ 1/4) : F x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sq_nonneg _)

theorem ratio : F (1 : K) / (1/16) = 27 := by
  norm_num [F]

end D6

def p (x : K) : K :=
  3392*x^6 + 2112*x^5 - 496*x^4 - 656*x^3 - 132*x^2 + 6*x - 1

theorem endpoint_signs :
    p (540789/1000000 : K) < 0 ∧ 0 < p (540790/1000000 : K) := by
  norm_num [p]

private def shifted (u : K) : K :=
  3392*u^6 + 12288*u^5 + 17504*u^4 + 12112*u^3 + 3960*u^2 + 430*u - 25

theorem strictMono_right : StrictMonoOn (p : K → K) (Set.Ici (1/2)) := by
  have shift (x : K) : p x = shifted (x - 1/2) := by
    unfold p shifted
    ring
  intro x hx y _hy hxy
  change 1/2 ≤ x at hx
  rw [shift x, shift y]
  unfold shifted
  gcongr

theorem isolated_root :
    ∃! x : ℝ, x ∈ Set.Ioo (540789/1000000) (540790/1000000) ∧ p x = 0 := by
  let a : ℝ := 540789/1000000
  let b : ℝ := 540790/1000000
  have hab : a ≤ b := by norm_num [a, b]
  have hs : p a < 0 ∧ 0 < p b := endpoint_signs
  have hc : Continuous (p : ℝ → ℝ) := by unfold p; fun_prop
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hab hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (p a) (p b) from ⟨hs.1.le, hs.2.le⟩)
  have ha : a < x := lt_of_le_of_ne hx.1 (by intro e; exact hs.1.ne (by simpa only [e] using hz))
  have hb : x < b := lt_of_le_of_ne hx.2 (by intro e; subst x; exact hs.2.ne' hz)
  refine ⟨x, ⟨⟨ha, hb⟩, hz⟩, ?_⟩
  intro y hy
  apply strictMono_right.injOn
  · change (1/2 : ℝ) ≤ y
    linarith [hy.1.1]
  · change (1/2 : ℝ) ≤ x
    change (540789/1000000 : ℝ) < x at ha
    linarith
  · exact hy.2.trans hz.symm

end TammesExactCerts
