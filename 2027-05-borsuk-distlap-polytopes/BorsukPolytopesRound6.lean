import Mathlib

/-! # Exact Distance-Laplacian Brouwer & Borsuk Polytope Certificates

Arithmetic certificates for the Distance-Laplacian Brouwer inequality
`U_r < W + Nat.choose (r + 2) 3` and rational Borsuk ball-covering ratios of:
1. The 5-demicube (`S^4`, `d = 5`, `N = 16`, `W = 160`)
2. The Schläfli polytope `2_21` (`S^5`, `d = 6`, `N = 27`, `W = 486`)
3. The 600-cell (`S^3`, `d = 4`, `N = 120`, `W = 20100`, exact `ℤ[√5]` spectrum)

Ranks are one-based: an index `i : Fin N` represents rank `r = i.val + 1`. -/

namespace BorsukPolytopesRound6

/-- Closed form for `Nat.choose (r + 2) 3` used to keep kernel verification fast
across all `120` ranks of the 600-cell without deep Pascal-triangle recursion. -/
lemma choose_add_two_three (r : Nat) :
    Nat.choose (r + 2) 3 = (r + 2) * (r + 1) * r / 6 := by
  induction r with
  | zero => decide
  | succ n ih =>
    have h2 : Nat.choose (n + 2) 2 = (n + 2) * (n + 1) / 2 := by
      rw [Nat.choose_two_right]
      simp
    have hstep : Nat.choose (n + 3) 3 = Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 := by
      exact Nat.choose_succ_succ (n + 2) 2
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
    rw [hstep, h2, ih]
    have hdiv2 : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(k + 1) * (2 * k + 1), ?_⟩
        rw [hk]
        ring
      · refine ⟨(2 * k + 3) * (k + 1), ?_⟩
        rw [hk]
        ring
    have hdiv6 : 6 ∣ (n + 2) * (n + 1) * n := by
      have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rcases hmod with h | h | h | h | h | h <;>
        exact Nat.dvd_of_mod_eq_zero (by
          simp [Nat.mul_mod, Nat.add_mod, h])
    have hdiv6' : 6 ∣ (n + 3) * (n + 2) * (n + 1) := by
      have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rcases hmod with h | h | h | h | h | h <;>
        exact Nat.dvd_of_mod_eq_zero (by
          simp [Nat.mul_mod, Nat.add_mod, h])
    rcases hdiv2 with ⟨a, ha⟩
    rcases hdiv6 with ⟨b, hb⟩
    rcases hdiv6' with ⟨c, hc⟩
    rw [hb, hc, ha]
    have hmul : 6 * (a + b) = 6 * c := by
      have h1 : 3 * (2 * a) + 6 * b = 6 * c := by
        rw [← ha, ← hb, ← hc]
        ring
      omega
    have hsimp : a + b = c := by omega
    simp [hsimp]

/-! ## 1. 5-Demicube (`S^4`, `d = 5`, `N = 16`, `W = 160`) -/

namespace Demicube5

def spectrum : List Nat :=
  List.replicate 5 24 ++ List.replicate 10 20 ++ [0]

def transmission : Nat := 10 * 1 + 5 * 2

def wiener : Nat := 16 * transmission / 2

def partialSum (r : Nat) : Nat := (spectrum.take r).sum

def bound (r : Nat) : Nat := wiener + Nat.choose (r + 2) 3

def slack (r : Nat) : Nat := bound r - partialSum r

theorem shell_totals : transmission = 20 ∧ wiener = 160 := by decide

theorem spectral_totals :
    spectrum.length = 16 ∧ spectrum.sum = 320 ∧ spectrum.sum = 2 * wiener := by decide

set_option maxRecDepth 8192 in
theorem all_ranks_strict : ∀ i : Fin 16, partialSum (i.val + 1) < bound (i.val + 1) := by
  decide

theorem rank_five : partialSum 5 = 120 ∧ bound 5 = 195 ∧ slack 5 = 75 := by decide

set_option maxRecDepth 8192 in
theorem unique_minimum : ∀ i : Fin 16, i.val + 1 ≠ 5 → 75 < slack (i.val + 1) := by
  decide

/-- Minimal 4-part Borsuk covering (max part size `k = 5`, `R^2 = 16/25`, `diam^2 = 16/5`):
ratio `(k - 1) / (4 * k) = 1 / 5 < 1 / 4` with exact margin `1 / 20`. -/
theorem borsuk_4parts :
    ((5 - 1 : ℚ) / (4 * 5)) = 1 / 5 ∧
    ((16 / 25 : ℚ) / (16 / 5)) = 1 / 5 ∧
    (1 / 5 : ℚ) < 1 / 4 ∧
    (1 / 4 : ℚ) - 1 / 5 = 1 / 20 := by
  norm_num

/-- `(d + 1) = 6`-part Borsuk covering (max part size `k = 4`, `R^2 = 3/5`, `diam^2 = 16/5`):
ratio `(k - 1) / (4 * k) = 3 / 16 < 1 / 4` with exact margin `1 / 16`. -/
theorem borsuk_6parts :
    ((4 - 1 : ℚ) / (4 * 4)) = 3 / 16 ∧
    ((3 / 5 : ℚ) / (16 / 5)) = 3 / 16 ∧
    (3 / 16 : ℚ) < 1 / 4 ∧
    (1 / 4 : ℚ) - 3 / 16 = 1 / 16 := by
  norm_num

end Demicube5

/-! ## 2. Schläfli Polytope `2_21` (`S^5`, `d = 6`, `N = 27`, `W = 486`) -/

namespace Schlafli221

def spectrum : List Nat :=
  List.replicate 6 42 ++ List.replicate 20 36 ++ [0]

def transmission : Nat := 16 * 1 + 10 * 2

def wiener : Nat := 27 * transmission / 2

def partialSum (r : Nat) : Nat := (spectrum.take r).sum

def bound (r : Nat) : Nat := wiener + Nat.choose (r + 2) 3

def slack (r : Nat) : Nat := bound r - partialSum r

theorem shell_totals : transmission = 36 ∧ wiener = 486 := by decide

theorem spectral_totals :
    spectrum.length = 27 ∧ spectrum.sum = 972 ∧ spectrum.sum = 2 * wiener := by decide

set_option maxRecDepth 16384 in
theorem all_ranks_strict : ∀ i : Fin 27, partialSum (i.val + 1) < bound (i.val + 1) := by
  decide

theorem ranks_seven_eight :
    partialSum 7 = 288 ∧ bound 7 = 570 ∧ slack 7 = 282 ∧
    partialSum 8 = 324 ∧ bound 8 = 606 ∧ slack 8 = 282 := by
  decide

set_option maxRecDepth 16384 in
theorem min_slack_le : ∀ i : Fin 27, 282 ≤ slack (i.val + 1) := by
  decide

set_option maxRecDepth 16384 in
theorem min_slack_ranks :
    ∀ i : Fin 27, i.val + 1 ≠ 7 → i.val + 1 ≠ 8 → 282 < slack (i.val + 1) := by
  decide

/-- Minimal 6-part Borsuk covering (max part size `k = 6`, `R^2 = 5/8`, `diam^2 = 3`):
ratio `(k - 1) / (4 * k) = 5 / 24 < 1 / 4` with exact margin `1 / 24`. -/
theorem borsuk_6parts :
    ((6 - 1 : ℚ) / (4 * 6)) = 5 / 24 ∧
    ((5 / 8 : ℚ) / 3) = 5 / 24 ∧
    (5 / 24 : ℚ) < 1 / 4 ∧
    (1 / 4 : ℚ) - 5 / 24 = 1 / 24 := by
  norm_num

/-- `(d + 1) = 7`-part Borsuk covering (max part size `k = 5`, `R^2 = 3/5`, `diam^2 = 3`):
ratio `(k - 1) / (4 * k) = 1 / 5 < 1 / 4` with exact margin `1 / 20`. -/
theorem borsuk_7parts :
    ((5 - 1 : ℚ) / (4 * 5)) = 1 / 5 ∧
    ((3 / 5 : ℚ) / 3) = 1 / 5 ∧
    (1 / 5 : ℚ) < 1 / 4 ∧
    (1 / 4 : ℚ) - 1 / 5 = 1 / 20 := by
  norm_num

end Schlafli221

/-! ## 3. 600-Cell (`S^3`, `d = 4`, `N = 120`, `W = 20100`) -/

namespace Cell600

/-- Exact `ℤ[√5]` spectrum of the `120 × 120` Distance-Laplacian in descending order:
a pair `(a, b)` encodes `a + b * √5`. -/
def spectrum : List (Int × Int) :=
  List.replicate 4 (366, 12) ++
  List.replicate 18 (340, 0) ++
  List.replicate 4 (366, -12) ++
  List.replicate 77 (336, 0) ++
  List.replicate 16 (330, 0) ++
  [(0, 0)]

def transmission : Nat := 12 * 1 + 32 * 2 + 42 * 3 + 32 * 4 + 1 * 5

def wiener : Nat := 120 * transmission / 2

def partialSumA (r : Nat) : Int := ((spectrum.take r).map Prod.fst).sum

def partialSumB (r : Nat) : Int := ((spectrum.take r).map Prod.snd).sum

def bound (r : Nat) : Nat := wiener + Nat.choose (r + 2) 3

def boundFast (r : Nat) : Nat := wiener + (r + 2) * (r + 1) * r / 6

lemma bound_eq_boundFast (r : Nat) : bound r = boundFast r := by
  simp only [bound, boundFast, choose_add_two_three]

/-- Exact integer upper bound on `U_r = a_r + b_r * √5` obtained from `12 * √5 < 27`
whenever `b_r ≥ 0` is a multiple of `12`. -/
def partialSumUpper (r : Nat) : Int := partialSumA r + (partialSumB r / 12) * 27

def slackLower (r : Nat) : Int := (boundFast r : Int) - partialSumUpper r

theorem shell_totals : transmission = 335 ∧ wiener = 20100 := by decide

set_option maxRecDepth 65536 in
theorem spectral_totals :
    spectrum.length = 120 ∧
    partialSumA 120 = 40200 ∧
    partialSumA 120 = 2 * (wiener : Int) ∧
    partialSumB 120 = 0 := by
  decide

/-- Consistency with the quadratic factor `x^2 - 732 x + 133236` of `det(x I - L_D)`. -/
theorem quadratic_factor_roots :
    (366 + 366 : Int) = 732 ∧ (366 * 366 - 5 * 12 * 12 : Int) = 133236 := by
  decide

/-- Pure integer radical bound: `(12√5)^2 = 720 < 729 = 27^2` and `26^2 = 676 < 720`. -/
theorem radical_sq_bounds : (26 : Nat) ^ 2 < 12 ^ 2 * 5 ∧ 12 ^ 2 * 5 < 27 ^ 2 := by
  decide

/-- Exact real upper bound `12 * √5 < 27`, whence `366 + 12 * √5 < 393`. -/
theorem top_eigenvalue_lt_393 :
    (12 : ℝ) * Real.sqrt 5 < 27 ∧ (366 : ℝ) + 12 * Real.sqrt 5 < 393 := by
  have hsq : ((12 : ℝ) * Real.sqrt 5) ^ 2 < (27 : ℝ) ^ 2 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      ((12 : ℝ) * Real.sqrt 5) ^ 2 = 144 * (Real.sqrt 5) ^ 2 := by ring
      _ = 144 * 5 := by rw [h5]
      _ < 27 ^ 2 := by norm_num
  have h12 : (12 : ℝ) * Real.sqrt 5 < 27 := by
    nlinarith [Real.sqrt_nonneg 5]
  exact ⟨h12, by linarith⟩

/-- Exact real lower bound `26 < 12 * √5`, whence `366 - 12 * √5 < 340`. -/
theorem third_eigenvalue_lt_340 :
    (26 : ℝ) < 12 * Real.sqrt 5 ∧ (366 : ℝ) - 12 * Real.sqrt 5 < 340 := by
  have hsq : (26 : ℝ) ^ 2 < ((12 : ℝ) * Real.sqrt 5) ^ 2 := by
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      (26 : ℝ) ^ 2 < 144 * 5 := by norm_num
      _ = 144 * (Real.sqrt 5) ^ 2 := by rw [h5]
      _ = ((12 : ℝ) * Real.sqrt 5) ^ 2 := by ring
  have h26 : (26 : ℝ) < 12 * Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  exact ⟨h26, by linarith⟩

set_option maxRecDepth 65536 in
/-- Pure `Int`/`Nat` verification at all `120/120` ranks:
- `partialSumB r` is nonnegative and divisible by `12`,
- `partialSumUpper r < boundFast r` (using `12√5 < 27`),
- and the exact radical inequality `5 * b_r^2 < (bound r - a_r)^2` holds. -/
theorem all_ranks_int_certificate :
    ∀ i : Fin 120,
      0 ≤ partialSumB (i.val + 1) ∧
      partialSumB (i.val + 1) % 12 = 0 ∧
      partialSumUpper (i.val + 1) < (boundFast (i.val + 1) : Int) ∧
      5 * (partialSumB (i.val + 1)) ^ 2 <
        ((boundFast (i.val + 1) : Int) - partialSumA (i.val + 1)) ^ 2 := by
  decide

/-- Strict Brouwer satisfaction at all `120/120` ranks over `ℝ` (exact `ℤ[√5]` partial sums). -/
theorem all_ranks_strict_real :
    ∀ i : Fin 120,
      (partialSumA (i.val + 1) : ℝ) + (partialSumB (i.val + 1) : ℝ) * Real.sqrt 5 <
        (bound (i.val + 1) : ℝ) := by
  intro i
  rw [bound_eq_boundFast]
  have hcert := all_ranks_int_certificate i
  have hb_nonneg : 0 ≤ partialSumB (i.val + 1) := hcert.1
  have hb_mod : partialSumB (i.val + 1) % 12 = 0 := hcert.2.1
  have hupper : partialSumUpper (i.val + 1) < (boundFast (i.val + 1) : Int) := hcert.2.2.1
  have h12 : (12 : ℝ) * Real.sqrt 5 < 27 := top_eigenvalue_lt_393.1
  have hdiv : partialSumB (i.val + 1) = 12 * (partialSumB (i.val + 1) / 12) := by
    omega
  have hq_nonneg : (0 : ℝ) ≤ ((partialSumB (i.val + 1) / 12 : Int) : ℝ) := by
    exact_mod_cast (show (0 : Int) ≤ partialSumB (i.val + 1) / 12 by omega)
  have hupper_r :
      (partialSumA (i.val + 1) : ℝ) + ((partialSumB (i.val + 1) / 12 : Int) : ℝ) * 27 <
        (boundFast (i.val + 1) : ℝ) := by
    have hcast :
        ((partialSumUpper (i.val + 1) : Int) : ℝ) < ((boundFast (i.val + 1) : Int) : ℝ) := by
      exact_mod_cast hupper
    simpa [partialSumUpper] using hcast
  have hb_cast :
      (partialSumB (i.val + 1) : ℝ) = 12 * ((partialSumB (i.val + 1) / 12 : Int) : ℝ) := by
    exact_mod_cast hdiv
  rw [hb_cast]
  nlinarith

/-- Exact values at the minimum-slack rank `r = 25`:
`U_25 = 8682 + 12√5`, `bound 25 = 23025`, integer slack lower bound `14316 > 14315`. -/
theorem rank_twenty_five :
    partialSumA 25 = 8682 ∧
    partialSumB 25 = 12 ∧
    boundFast 25 = 23025 ∧
    slackLower 25 = 14316 ∧
    14315 < slackLower 25 := by
  decide

set_option maxRecDepth 65536 in
/-- Unique minimum of the integer slack lower bound occurs at `r = 25` (`14316 > 14315`). -/
theorem unique_minimum_slack_lower :
    ∀ i : Fin 120, i.val + 1 ≠ 25 → 14316 < slackLower (i.val + 1) := by
  decide

/-- Exact real slack at `r = 25`: `bound 25 - (8682 + 12√5) = 14343 - 12√5 > 14316 > 14315`. -/
theorem rank_twenty_five_real_slack :
    (14315 : ℝ) < (bound 25 : ℝ) - ((partialSumA 25 : ℝ) + (partialSumB 25 : ℝ) * Real.sqrt 5) := by
  rw [bound_eq_boundFast]
  have h25 := rank_twenty_five
  have h12 : (12 : ℝ) * Real.sqrt 5 < 27 := top_eigenvalue_lt_393.1
  have ha : (partialSumA 25 : ℝ) = 8682 := by exact_mod_cast h25.1
  have hb : (partialSumB 25 : ℝ) = 12 := by exact_mod_cast h25.2.1
  have hbd : (boundFast 25 : ℝ) = 23025 := by exact_mod_cast h25.2.2.1
  rw [ha, hb, hbd]
  linarith

end Cell600

end BorsukPolytopesRound6

#print axioms BorsukPolytopesRound6.choose_add_two_three
#print axioms BorsukPolytopesRound6.Demicube5.shell_totals
#print axioms BorsukPolytopesRound6.Demicube5.spectral_totals
#print axioms BorsukPolytopesRound6.Demicube5.all_ranks_strict
#print axioms BorsukPolytopesRound6.Demicube5.rank_five
#print axioms BorsukPolytopesRound6.Demicube5.unique_minimum
#print axioms BorsukPolytopesRound6.Demicube5.borsuk_4parts
#print axioms BorsukPolytopesRound6.Demicube5.borsuk_6parts
#print axioms BorsukPolytopesRound6.Schlafli221.shell_totals
#print axioms BorsukPolytopesRound6.Schlafli221.spectral_totals
#print axioms BorsukPolytopesRound6.Schlafli221.all_ranks_strict
#print axioms BorsukPolytopesRound6.Schlafli221.ranks_seven_eight
#print axioms BorsukPolytopesRound6.Schlafli221.min_slack_le
#print axioms BorsukPolytopesRound6.Schlafli221.min_slack_ranks
#print axioms BorsukPolytopesRound6.Schlafli221.borsuk_6parts
#print axioms BorsukPolytopesRound6.Schlafli221.borsuk_7parts
#print axioms BorsukPolytopesRound6.Cell600.bound_eq_boundFast
#print axioms BorsukPolytopesRound6.Cell600.shell_totals
#print axioms BorsukPolytopesRound6.Cell600.spectral_totals
#print axioms BorsukPolytopesRound6.Cell600.quadratic_factor_roots
#print axioms BorsukPolytopesRound6.Cell600.radical_sq_bounds
#print axioms BorsukPolytopesRound6.Cell600.top_eigenvalue_lt_393
#print axioms BorsukPolytopesRound6.Cell600.third_eigenvalue_lt_340
#print axioms BorsukPolytopesRound6.Cell600.all_ranks_int_certificate
#print axioms BorsukPolytopesRound6.Cell600.all_ranks_strict_real
#print axioms BorsukPolytopesRound6.Cell600.rank_twenty_five
#print axioms BorsukPolytopesRound6.Cell600.unique_minimum_slack_lower
#print axioms BorsukPolytopesRound6.Cell600.rank_twenty_five_real_slack
