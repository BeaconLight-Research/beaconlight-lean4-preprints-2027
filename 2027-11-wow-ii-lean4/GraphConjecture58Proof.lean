/-
Written on the Wall II — Structural Arithmetic Reductions (#58 & #40)
Standalone core Lean 4.27.0 module (zero external imports, 0 sorry, 0 native_decide).
-/

namespace WrittenOnTheWallII.GraphConjecture58Proof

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
  · have hcases : f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by omega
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

#print axioms WrittenOnTheWallII.GraphConjecture58Proof.traceableReduction
#print axioms WrittenOnTheWallII.GraphConjecture58Proof.squareCliqueThreshold
#print axioms WrittenOnTheWallII.GraphConjecture58Proof.excludeSmallOrder
