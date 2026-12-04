import Mathlib

/-! Arithmetic certificate for the distance Laplacian of the 24-cell.
The graph-theoretic derivation of the shell counts and spectrum is in the paper.
Ranks are one-based: the index i : Fin 24 represents rank i.val + 1. -/

namespace BorsukDistLap

def spectrum : List Nat :=
  List.replicate 4 46 ++ List.replicate 17 40 ++ List.replicate 2 36 ++ [0]

def transmission : Nat := 8 + 2 * 14 + 3

def wiener : Nat := 24 * transmission / 2

def partialSum (r : Nat) : Nat := (spectrum.take r).sum

def bound (r : Nat) : Nat := wiener + Nat.choose (r + 2) 3

def slack (r : Nat) : Nat := bound r - partialSum r

theorem shell_totals : transmission = 39 ∧ wiener = 468 := by decide

theorem spectral_totals : spectrum.length = 24 ∧ spectrum.sum = 2 * wiener := by decide

set_option maxRecDepth 8192 in
theorem all_ranks_strict : ∀ i : Fin 24, partialSum (i.val + 1) < bound (i.val + 1) := by
  decide

theorem rank_eight : partialSum 8 = 344 ∧ bound 8 = 588 ∧ slack 8 = 244 := by decide

set_option maxRecDepth 8192 in
theorem unique_minimum : ∀ i : Fin 24, i.val + 1 ≠ 8 → 244 < slack (i.val + 1) := by
  decide

end BorsukDistLap

#print axioms BorsukDistLap.shell_totals
#print axioms BorsukDistLap.spectral_totals
#print axioms BorsukDistLap.all_ranks_strict
#print axioms BorsukDistLap.rank_eight
#print axioms BorsukDistLap.unique_minimum
