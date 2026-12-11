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
# Written on the Wall II — Structural Arithmetic Reductions (#58 & #40)

Arithmetic reductions underlying the minimum 26-vertex counterexample (`C_4 + K_22`)
for WOWII Conjecture 58 (`S ≥ 4(b - f)` 2-core deficiency bound) and the traceable-graph
exclusion (`f ≥ α + 1`, `b ≤ 2α`) for Conjecture 40.
-/

namespace WrittenOnTheWallII.GraphConjecture58Proof

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

theorem traceableReduction (f b α : Nat)
    (hf : α + 1 ≤ f) (hb : b ≤ 2 * α) :
    1 + b + 1 ≤ 2 * f := by omega

theorem squareCliqueThreshold (m : Nat) :
    5 * ((m + 4) + 5) < (m + 4) * 6 ↔ 22 ≤ m := by omega

theorem excludeSmallOrder (n f d S : Nat)
    (hn : n ≤ 25) (hf : 3 ≤ f) (hd : 0 < d)
    (hclasses : d + 2 ≤ f) (hexcess : 4 * d + 1 ≤ S)
    (h3 : f = 3 → n ≤ S)
    (h41 : f = 4 → d = 1 → n ≤ S + 1)
    (h42 : f = 4 → d = 2 → n + 4 ≤ S)
    (h52 : f = 5 → d = 2 → 10 ≤ S)
    (h53 : f = 5 → d = 3 → 15 ≤ S) :
    n * d ≤ f * S := by
  by_cases h7 : 7 ≤ f
  · calc
      n * d ≤ 25 * d := Nat.mul_le_mul_right d hn
      _ ≤ 28 * d := Nat.mul_le_mul_right d (by decide)
      _ = 7 * (4 * d) := by omega
      _ ≤ f * S := Nat.mul_le_mul h7 (by omega)
  have hcases : f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by omega
  rcases hcases with h | h | h | h
  · have hd1 : d = 1 := by omega
    have hh := h3 h
    subst f
    subst d
    omega
  · have hds : d = 1 ∨ d = 2 := by omega
    rcases hds with hd' | hd'
    · have hh := h41 h hd'
      subst f
      subst d
      omega
    · have hh := h42 h hd'
      subst f
      subst d
      omega
  · have hds : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hds with hd' | hd' | hd'
    · subst f
      subst d
      omega
    · have hh := h52 h hd'
      subst f
      subst d
      omega
    · have hh := h53 h hd'
      subst f
      subst d
      omega
  · have hnd : n * d ≤ 25 * d := Nat.mul_le_mul_right d hn
    subst f
    omega

end WrittenOnTheWallII.GraphConjecture58Proof
