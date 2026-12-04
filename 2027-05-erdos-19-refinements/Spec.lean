import Std

/-! Bit i splits the translate i + {0, 1, 3, 9} into all six pairs.
The full package proves this statement with `Erdos19.exact_chromatic_index`. -/
namespace Erdos19Spec
abbrev Point := Fin 13
abbrev Edge := Fin 91
abbrev Mask := Fin 8192
def line (i : Point) : List Point := [i, i+1, i+3, i+9]

-- The seven edge labels for each line list the intact line first.
def vertices (e : Edge) : List Point :=
  let i : Point := ⟨e.val / 7, by have := e.isLt; omega⟩
  match e.val % 7 with
  | 0 => line i
  | 1 => [i, i+1]   | 2 => [i, i+3]   | 3 => [i, i+9]
  | 4 => [i+1, i+3] | 5 => [i+1, i+9] | _ => [i+3, i+9]
def edges (m : Mask) : List Edge := (List.finRange 13).flatMap fun i =>
  let label (j : Fin 7) : Edge :=
    ⟨7*i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  if m.val.testBit i.val then [1, 2, 3, 4, 5, 6].map label else [label 0]

-- The classes are matchings and partition the active edges.
def Colorable (m : Mask) (k : Nat) : Prop :=
  ∃ classes : List (List Edge), classes.length ≤ k ∧ classes.flatten.Perm (edges m) ∧
    ∀ c ∈ classes, (c.flatMap vertices).Nodup
def indexFormula (m : Mask) : Nat :=
  let lines := List.finRange 13
  let split := fun (i : Point) => m.val.testBit i.val
  let t := (lines.filter split).length
  let through (p : Point) := (lines.filter fun i => split i && (line i).contains p).length
  let Δ := (lines.map fun p => 4 + 2 * through p).foldl max 0
  max (max (13 - t) ((13 + 2*t + 2) / 3)) Δ

def Statement : Prop := ∀ m : Mask,
  Colorable m (indexFormula m) ∧ ∀ k, Colorable m k → indexFormula m ≤ k
end Erdos19Spec
