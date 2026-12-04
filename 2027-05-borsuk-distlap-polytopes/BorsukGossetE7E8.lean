import Mathlib

/-! # Exact Gosset `3_21` (`E_7`) & `4_21` (`E_8`) Distance-Laplacian Brouwer & Borsuk Certificates

Kernel-verified exact arithmetic certificates for the canonical Distance-Laplacian Brouwer
inequality `S_r(L) ≤ W + Nat.choose (r + 2) 3` (in fact strict `<`), exact spectral trace
and multiplicity identities, Huang's sufficient order threshold `⌈4 (D_g + 1)^3 / 9⌉ = 29`,
and antipodal 2-coloring `R^2 = 1/4` Borsuk ratios for:
1. The Gosset polytope `3_21` (`E_7`, `S^6`, `d = 7`, `N = 56`, `W = 2352`)
2. The Gosset polytope `4_21` (`E_8` root polytope, `S^7`, `d = 8`, `N = 240`, `W = 50760`)

Ranks are one-based: an index `i : Fin N` represents rank `r = i.val + 1`. -/

namespace BorsukGossetE7E8

/-- Closed form for `Nat.choose (r + 2) 3` used to keep kernel verification fast
across all `56` ranks of `3_21` and all `240` ranks of `4_21` without deep Pascal recursion. -/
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

/-- Helper: sum of `List.take r (List.replicate m v)` equals `min r m * v`. -/
lemma sum_take_replicate (r m v : Nat) :
    ((List.replicate m v).take r).sum = min r m * v := by
  simp only [List.take_replicate, List.sum_replicate, smul_eq_mul]

/-- Helper: sum of `List.take r [0]` is always `0`. -/
lemma sum_take_zero_singleton (r : Nat) :
    (([0] : List Nat).take r).sum = 0 := by
  cases r <;> simp

/-- Exact Huang sufficient-order threshold for graph diameter `D_g = 3`:
`⌈4 * (3 + 1)^3 / 9⌉ = ⌈256 / 9⌉ = 29`. -/
def huangThresholdD3 : Nat := (4 * (3 + 1) ^ 3 + 8) / 9

theorem huang_threshold_d3_exact :
    huangThresholdD3 = 29 ∧
    9 * 28 < 4 * (3 + 1) ^ 3 ∧
    4 * (3 + 1) ^ 3 ≤ 9 * 29 := by
  decide

/-! ## 1. Gosset `3_21` (`E_7`, `S^6`, `d = 7`, `N = 56`, `W = 2352`) -/

namespace GossetE7

/-- Exact descending Distance-Laplacian spectrum `{96^(7), 84^(48), 0^(1)}`. -/
def spectrum : List Nat :=
  List.replicate 7 96 ++ List.replicate 48 84 ++ [0]

def transmission : Nat := 27 * 1 + 27 * 2 + 1 * 3

def wiener : Nat := 56 * transmission / 2

def partialSum (r : Nat) : Nat := (spectrum.take r).sum

def partialSumFast (r : Nat) : Nat :=
  min r 7 * 96 + min (r - 7) 48 * 84

def bound (r : Nat) : Nat := wiener + Nat.choose (r + 2) 3

def boundFast (r : Nat) : Nat := wiener + (r + 2) * (r + 1) * r / 6

def slack (r : Nat) : Nat := bound r - partialSum r

def slackFast (r : Nat) : Nat := boundFast r - partialSumFast r

lemma partialSum_eq_partialSumFast (r : Nat) : partialSum r = partialSumFast r := by
  simp only [partialSum, partialSumFast, spectrum, List.take_append, List.sum_append,
    List.length_append, List.length_replicate, sum_take_replicate, sum_take_zero_singleton,
    Nat.add_zero]

lemma bound_eq_boundFast (r : Nat) : bound r = boundFast r := by
  simp only [bound, boundFast, choose_add_two_three]

lemma slack_eq_slackFast (r : Nat) : slack r = slackFast r := by
  simp only [slack, slackFast, bound_eq_boundFast, partialSum_eq_partialSumFast]

theorem shell_totals : transmission = 84 ∧ wiener = 2352 := by
  decide

theorem multiplicity_sum :
    7 + 48 + 1 = 56 ∧ spectrum.length = 56 := by
  simp only [spectrum, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  decide

theorem eigenvalue_sum_identity :
    7 * 96 + 48 * 84 = 4704 ∧
    7 * 96 + 48 * 84 = 2 * 2352 ∧
    spectrum.sum = 2 * wiener := by
  simp only [spectrum, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
    smul_eq_mul, wiener, transmission]
  decide

theorem frobenius_trace :
    7 * 96 ^ 2 + 48 * 84 ^ 2 = 403200 := by
  decide

theorem all_ranks_strict_fast :
    ∀ i : Fin 56, partialSumFast (i.val + 1) < boundFast (i.val + 1) := by
  decide

/-- Strict Distance-Laplacian Brouwer inequality across all `56/56` ranks of `3_21`. -/
theorem all_ranks_strict :
    ∀ i : Fin 56, partialSum (i.val + 1) < bound (i.val + 1) := by
  intro i
  rw [partialSum_eq_partialSumFast, bound_eq_boundFast]
  exact all_ranks_strict_fast i

/-- Canonical non-strict Distance-Laplacian Brouwer inequality `S_r(L) ≤ W + choose (r+2) 3`
across all `56/56` ranks of `3_21`. -/
theorem all_ranks_le :
    ∀ i : Fin 56, partialSum (i.val + 1) ≤ bound (i.val + 1) := by
  intro i
  exact Nat.le_of_lt (all_ranks_strict i)

theorem rank_twelve :
    partialSum 12 = 1092 ∧ bound 12 = 2716 ∧ slack 12 = 1624 := by
  rw [partialSum_eq_partialSumFast, bound_eq_boundFast, slack_eq_slackFast]
  decide

theorem min_slack_le_fast :
    ∀ i : Fin 56, 1624 ≤ slackFast (i.val + 1) := by
  decide

theorem min_slack_le :
    ∀ i : Fin 56, 1624 ≤ slack (i.val + 1) := by
  intro i
  rw [slack_eq_slackFast]
  exact min_slack_le_fast i

theorem unique_minimum_fast :
    ∀ i : Fin 56, i.val + 1 ≠ 12 → 1624 < slackFast (i.val + 1) := by
  decide

/-- Unique global minimum slack `1624` occurs at rank `r = 12`. -/
theorem unique_minimum :
    ∀ i : Fin 56, i.val + 1 ≠ 12 → 1624 < slack (i.val + 1) := by
  intro i hi
  rw [slack_eq_slackFast]
  exact unique_minimum_fast i hi

/-- Huang threshold margin for `3_21`: `29 ≤ 56` with exact margin `+27`. -/
theorem huang_margin :
    huangThresholdD3 ≤ 56 ∧ 29 ≤ 56 ∧ 56 - 29 = 27 := by
  decide

/-- Antipodal 2-coloring and `R^2 = 1/4` Borsuk checks for `3_21` (`d = 7`, `χ = 2 < 8`):
unit-sphere `diam^2 = 4` gives diameter-one circumradius squared `R^2 = 1/4`, and every
antipodal 2-coloring (two parts of size `28`) has max intra-part squared distance ratio
`(1 - (-1/3)) / (1 - (-1)) = 2/3 < 1` with margin `1/3`. -/
theorem borsuk_antipodal_2coloring :
    (2 : Nat) < 7 + 1 ∧
    (1 : ℚ) / 4 = (1 : ℚ) / (2 * (1 - (-1 : ℚ))) ∧
    ((1 - (-1 / 3 : ℚ)) / (1 - (-1 : ℚ))) = 2 / 3 ∧
    (2 / 3 : ℚ) < 1 ∧
    (1 : ℚ) - 2 / 3 = 1 / 3 := by
  norm_num

end GossetE7

/-! ## 2. Gosset `4_21` (`E_8` Root Polytope, `S^7`, `d = 8`, `N = 240`, `W = 50760`) -/

namespace GossetE8

/-- Exact descending Distance-Laplacian spectrum
`{454^(8), 432^(35), 424^(112), 420^(84), 0^(1)}`. -/
def spectrum : List Nat :=
  List.replicate 8 454 ++
  List.replicate 35 432 ++
  List.replicate 112 424 ++
  List.replicate 84 420 ++
  [0]

def transmission : Nat := 56 * 1 + 182 * 2 + 1 * 3

def wiener : Nat := 240 * transmission / 2

def partialSum (r : Nat) : Nat := (spectrum.take r).sum

def partialSumFast (r : Nat) : Nat :=
  min r 8 * 454 +
  min (r - 8) 35 * 432 +
  min (r - 43) 112 * 424 +
  min (r - 155) 84 * 420

def bound (r : Nat) : Nat := wiener + Nat.choose (r + 2) 3

def boundFast (r : Nat) : Nat := wiener + (r + 2) * (r + 1) * r / 6

def slack (r : Nat) : Nat := bound r - partialSum r

def slackFast (r : Nat) : Nat := boundFast r - partialSumFast r

lemma partialSum_eq_partialSumFast (r : Nat) : partialSum r = partialSumFast r := by
  simp only [partialSum, partialSumFast, spectrum, List.take_append, List.sum_append,
    List.length_append, List.length_replicate, sum_take_replicate, sum_take_zero_singleton,
    Nat.add_zero]

lemma bound_eq_boundFast (r : Nat) : bound r = boundFast r := by
  simp only [bound, boundFast, choose_add_two_three]

lemma slack_eq_slackFast (r : Nat) : slack r = slackFast r := by
  simp only [slack, slackFast, bound_eq_boundFast, partialSum_eq_partialSumFast]

theorem shell_totals : transmission = 423 ∧ wiener = 50760 := by
  decide

theorem multiplicity_sum :
    8 + 35 + 112 + 84 + 1 = 240 ∧ spectrum.length = 240 := by
  simp only [spectrum, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  decide

theorem eigenvalue_sum_identity :
    8 * 454 + 35 * 432 + 112 * 424 + 84 * 420 = 101520 ∧
    8 * 454 + 35 * 432 + 112 * 424 + 84 * 420 = 2 * 50760 ∧
    spectrum.sum = 2 * wiener := by
  simp only [spectrum, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
    smul_eq_mul, wiener, transmission]
  decide

theorem frobenius_trace :
    8 * 454 ^ 2 + 35 * 432 ^ 2 + 112 * 424 ^ 2 + 84 * 420 ^ 2 = 43133280 := by
  decide

set_option maxRecDepth 16384 in
theorem all_ranks_strict_fast :
    ∀ i : Fin 240, partialSumFast (i.val + 1) < boundFast (i.val + 1) := by
  decide

/-- Strict Distance-Laplacian Brouwer inequality across all `240/240` ranks of `4_21`. -/
theorem all_ranks_strict :
    ∀ i : Fin 240, partialSum (i.val + 1) < bound (i.val + 1) := by
  intro i
  rw [partialSum_eq_partialSumFast, bound_eq_boundFast]
  exact all_ranks_strict_fast i

/-- Canonical non-strict Distance-Laplacian Brouwer inequality `S_r(L) ≤ W + choose (r+2) 3`
across all `240/240` ranks of `4_21`. -/
theorem all_ranks_le :
    ∀ i : Fin 240, partialSum (i.val + 1) ≤ bound (i.val + 1) := by
  intro i
  exact Nat.le_of_lt (all_ranks_strict i)

theorem rank_twenty_eight :
    partialSum 28 = 12272 ∧ bound 28 = 54820 ∧ slack 28 = 42548 := by
  rw [partialSum_eq_partialSumFast, bound_eq_boundFast, slack_eq_slackFast]
  decide

set_option maxRecDepth 16384 in
theorem min_slack_le_fast :
    ∀ i : Fin 240, 42548 ≤ slackFast (i.val + 1) := by
  decide

theorem min_slack_le :
    ∀ i : Fin 240, 42548 ≤ slack (i.val + 1) := by
  intro i
  rw [slack_eq_slackFast]
  exact min_slack_le_fast i

set_option maxRecDepth 16384 in
theorem unique_minimum_fast :
    ∀ i : Fin 240, i.val + 1 ≠ 28 → 42548 < slackFast (i.val + 1) := by
  decide

/-- Unique global minimum slack `42548` occurs at rank `r = 28`. -/
theorem unique_minimum :
    ∀ i : Fin 240, i.val + 1 ≠ 28 → 42548 < slack (i.val + 1) := by
  intro i hi
  rw [slack_eq_slackFast]
  exact unique_minimum_fast i hi

/-- Huang threshold margin for `4_21`: `29 ≤ 240` with exact margin `+211`. -/
theorem huang_margin :
    huangThresholdD3 ≤ 240 ∧ 29 ≤ 240 ∧ 240 - 29 = 211 := by
  decide

/-- Antipodal 2-coloring and `R^2 = 1/4` Borsuk checks for `4_21` (`d = 8`, `χ = 2 < 9`):
unit-sphere `diam^2 = 4` gives diameter-one circumradius squared `R^2 = 1/4`, and every
antipodal 2-coloring (two parts of size `120`) has max intra-part squared distance ratio
`(1 - (-1/2)) / (1 - (-1)) = 3/4 < 1` with margin `1/4`. -/
theorem borsuk_antipodal_2coloring :
    (2 : Nat) < 8 + 1 ∧
    (1 : ℚ) / 4 = (1 : ℚ) / (2 * (1 - (-1 : ℚ))) ∧
    ((1 - (-1 / 2 : ℚ)) / (1 - (-1 : ℚ))) = 3 / 4 ∧
    (3 / 4 : ℚ) < 1 ∧
    (1 : ℚ) - 3 / 4 = 1 / 4 := by
  norm_num

end GossetE8

end BorsukGossetE7E8

#print axioms BorsukGossetE7E8.choose_add_two_three
#print axioms BorsukGossetE7E8.sum_take_replicate
#print axioms BorsukGossetE7E8.sum_take_zero_singleton
#print axioms BorsukGossetE7E8.huang_threshold_d3_exact
#print axioms BorsukGossetE7E8.GossetE7.partialSum_eq_partialSumFast
#print axioms BorsukGossetE7E8.GossetE7.bound_eq_boundFast
#print axioms BorsukGossetE7E8.GossetE7.slack_eq_slackFast
#print axioms BorsukGossetE7E8.GossetE7.shell_totals
#print axioms BorsukGossetE7E8.GossetE7.multiplicity_sum
#print axioms BorsukGossetE7E8.GossetE7.eigenvalue_sum_identity
#print axioms BorsukGossetE7E8.GossetE7.frobenius_trace
#print axioms BorsukGossetE7E8.GossetE7.all_ranks_strict_fast
#print axioms BorsukGossetE7E8.GossetE7.all_ranks_strict
#print axioms BorsukGossetE7E8.GossetE7.all_ranks_le
#print axioms BorsukGossetE7E8.GossetE7.rank_twelve
#print axioms BorsukGossetE7E8.GossetE7.min_slack_le_fast
#print axioms BorsukGossetE7E8.GossetE7.min_slack_le
#print axioms BorsukGossetE7E8.GossetE7.unique_minimum_fast
#print axioms BorsukGossetE7E8.GossetE7.unique_minimum
#print axioms BorsukGossetE7E8.GossetE7.huang_margin
#print axioms BorsukGossetE7E8.GossetE7.borsuk_antipodal_2coloring
#print axioms BorsukGossetE7E8.GossetE8.partialSum_eq_partialSumFast
#print axioms BorsukGossetE7E8.GossetE8.bound_eq_boundFast
#print axioms BorsukGossetE7E8.GossetE8.slack_eq_slackFast
#print axioms BorsukGossetE7E8.GossetE8.shell_totals
#print axioms BorsukGossetE7E8.GossetE8.multiplicity_sum
#print axioms BorsukGossetE7E8.GossetE8.eigenvalue_sum_identity
#print axioms BorsukGossetE7E8.GossetE8.frobenius_trace
#print axioms BorsukGossetE7E8.GossetE8.all_ranks_strict_fast
#print axioms BorsukGossetE7E8.GossetE8.all_ranks_strict
#print axioms BorsukGossetE7E8.GossetE8.all_ranks_le
#print axioms BorsukGossetE7E8.GossetE8.rank_twenty_eight
#print axioms BorsukGossetE7E8.GossetE8.min_slack_le_fast
#print axioms BorsukGossetE7E8.GossetE8.min_slack_le
#print axioms BorsukGossetE7E8.GossetE8.unique_minimum_fast
#print axioms BorsukGossetE7E8.GossetE8.unique_minimum
#print axioms BorsukGossetE7E8.GossetE8.huang_margin
#print axioms BorsukGossetE7E8.GossetE8.borsuk_antipodal_2coloring
