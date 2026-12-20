import Std

/-! Standalone zero-dependency specifications for the binary intact/all-pairs
line refinements of both `PG(2,3)` (`Erdos19Spec.Statement`) and `AG(2,3)`
(`Erdos19AG23Spec.Statement`).

- `Erdos19.exact_chromatic_index` (in `lean-pg23/`) inhabits `Erdos19Spec.Statement`.
- `Erdos19AG23.exact_chromatic_index` (in `lean-ag23/`) inhabits `Erdos19AG23Spec.Statement`.
-/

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

namespace Erdos19AG23Spec
abbrev Point := Fin 9
abbrev Line := Fin 12
abbrev Edge := Fin 48
abbrev Mask := Fin 4096

def pointOn (i : Line) (t : Fin 3) : Point :=
  let d := i.val / 3
  let b := i.val % 3
  if d = 3 then ⟨b + 3 * t.val, by dsimp [b]; omega⟩
  else ⟨t.val + 3 * ((d * t.val + b) % 3), by omega⟩

def linePoints (i : Line) : List Point := [pointOn i 0, pointOn i 1, pointOn i 2]

-- The four edge labels for each affine line list the intact 3-edge first.
def vertices (e : Edge) : List Point :=
  let i : Line := ⟨e.val / 4, by have := e.isLt; omega⟩
  let p := pointOn i
  match e.val % 4 with
  | 0 => linePoints i
  | 1 => [p 0, p 1]
  | 2 => [p 0, p 2]
  | _ => [p 1, p 2]

def edges (m : Mask) : List Edge := (List.finRange 12).flatMap fun i =>
  let label (j : Fin 4) : Edge :=
    ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  if m.val.testBit i.val then [1, 2, 3].map label else [label 0]

def Colorable (m : Mask) (k : Nat) : Prop :=
  ∃ classes : List (List Edge), classes.length ≤ k ∧ classes.flatten.Perm (edges m) ∧
    ∀ c ∈ classes, (c.flatMap vertices).Nodup

def indexFormula (m : Mask) : Nat :=
  let lines := List.finRange 12
  let t := (lines.filter fun i => m.val.testBit i.val).length
  let deg (p : Point) :=
    4 + (lines.filter fun i => m.val.testBit i.val && (linePoints i).contains p).length
  let ds := (List.finRange 9).map deg
  let exc : Bool :=
    t == 1 || (t == 2 && ds.foldl max 0 == 5) ||
    (t == 4 && ds.count 6 == 5) || (t == 7 && ds.count 4 != 0)
  max ((12 + 2 * t + 3) / 4) (ds.foldl max 0) + (if exc then 1 else 0)

def Statement : Prop := ∀ m : Mask,
  Colorable m (indexFormula m) ∧ ∀ k, Colorable m k → indexFormula m ≤ k
end Erdos19AG23Spec
