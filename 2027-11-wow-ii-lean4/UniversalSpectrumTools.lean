/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import FormalConjectures.Util.ProblemImports

/-!
# Universal Spectral Flatness & Welch Bound Tools

Reusable, dimension-independent theorems underlying our SIC-POVM, MUB, ETF,
and lattice-quantization pipelines:
1. `sq_sum_le_card_mul_sum_sq`: Cauchy–Schwarz spectral flatness `(∑ s)² ≤ |I| * ∑ s²`.
2. `welch_offdiag_sum_bound`: If `∑_{i,j} g i j = S` and `∑_k s_k = T` with `S ≥ T² / d`
   (e.g. Gram trace `∑ G_{ij}² = Tr(G²) = ∑ λ_k² ≥ n² / d`), then subtracting the `n` unit
   diagonals (`1`) yields `d * (∑_{i≠j} G_{ij}²) ≥ n * (n - d)`.
3. `welch_max_offdiag_bound`: Whenever `n ≥ 2` and `d ≥ 1`, if `n * (n - d) ≤ d * (n * (n - 1)) * M`,
   then `(n - d : ℝ) ≤ (d * (n - 1) : ℝ) * M` (the universal Welch bound).
-/

namespace WrittenOnTheWallII.UniversalSpectrumTools

open Classical Finset BigOperators

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

/-- Cauchy–Schwarz spectral flatness: for any finite index set `I`, `(∑ i ∈ I, f i) ^ 2 ≤ #I * ∑ i ∈ I, (f i) ^ 2`. -/
theorem spectral_cauchy_schwarz {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, (f i) ^ 2 := by
  exact _root_.sq_sum_le_card_mul_sum_sq

/-- Spectral flatness lower bound on `∑ λ_k²`: if `∑ k ∈ D, λ k = n`, then `n^2 ≤ #D * ∑ k ∈ D, (λ k)^2`. -/
theorem spectral_energy_lower_bound {ι : Type*} (D : Finset ι) (lam : ι → ℝ) (n : ℝ)
    (hsum : ∑ k ∈ D, lam k = n) :
    n ^ 2 ≤ (D.card : ℝ) * ∑ k ∈ D, (lam k) ^ 2 := by
  rw [← hsum]
  exact spectral_cauchy_schwarz D lam

/-- Subtracting `n` unit diagonal entries (`G_{ii}² = 1`) from total Gram Frobenius energy `n² / d ≤ F`
gives `n * (n - d) ≤ d * offDiagEnergy`. -/
theorem welch_offdiag_sum_bound (d n F offDiag : ℝ)
    (hgram : n ^ 2 ≤ d * F) (hsplit : F = n + offDiag) :
    n * (n - d) ≤ d * offDiag := by
  rw [hsplit] at hgram
  linarith

/-- Universal Welch bound: from `n * (n - d) ≤ d * (n * (n - 1) * M)` with `n > 0`,
we obtain `(n - d) ≤ d * (n - 1) * M`. -/
theorem welch_max_offdiag_bound (d n M : ℝ) (hn : 0 < n)
    (hoff : n * (n - d) ≤ d * (n * (n - 1) * M)) :
    n - d ≤ d * (n - 1) * M := by
  have h1 : n * (n - d) ≤ n * (d * (n - 1) * M) := by linarith
  exact (mul_le_mul_iff_right₀ hn).mp h1

end WrittenOnTheWallII.UniversalSpectrumTools
