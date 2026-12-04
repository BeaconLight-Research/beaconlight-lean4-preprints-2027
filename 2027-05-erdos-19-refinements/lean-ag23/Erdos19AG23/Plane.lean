import Std

/-! Points are numbered x + 3y. Line 3d+b has slope d and intercept b
for d < 3, and equation x=b for d=3. A set bit selects all three pairs. -/
namespace Erdos19AG23
abbrev Point := Fin 9
abbrev Line := Fin 12
abbrev Edge := Fin 48
abbrev Mask := Fin 4096

def pointOn (i : Line) (t : Fin 3) : Point :=
  let d := i.val / 3
  let b := i.val % 3
  if d = 3 then ⟨b + 3*t.val, by dsimp [b]; omega⟩
  else ⟨t.val + 3*((d*t.val+b)%3), by omega⟩
def linePoints (i : Line) := [pointOn i 0, pointOn i 1, pointOn i 2]
def parent (e : Edge) : Line := ⟨e.val / 4, by have := e.isLt; omega⟩
def intact (e : Edge) : Bool := e.val % 4 == 0
def vertices (e : Edge) : List Point :=
  let p := pointOn (parent e)
  match e.val % 4 with
  | 0 => linePoints (parent e)
  | 1 => [p 0,p 1]
  | 2 => [p 0,p 2]
  | _ => [p 1,p 2]
def active (m : Mask) (e : Edge) : Bool :=
  m.val.testBit (parent e).val != intact e
def label (i : Line) (j : Fin 4) : Edge := ⟨4*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩
def block (i : Line) (split : Bool) : List Edge :=
  if split then [label i 1,label i 2,label i 3] else [label i 0]
def edges (m : Mask) := (List.finRange 12).flatMap (fun i => block i (m.val.testBit i.val))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem ag23_structure :
    (∀ i : Line, (linePoints i).Nodup ∧ (linePoints i).length = 3) ∧
    (∀ p : Point, ((List.finRange 12).filter (fun i => (linePoints i).contains p)).length = 4) ∧
    (∀ p q : Point, p ≠ q →
      ((List.finRange 12).filter (fun i => (linePoints i).contains p && (linePoints i).contains q)).length = 1) ∧
    (∀ i j : Line, i ≠ j →
      ((linePoints i).filter (linePoints j).contains).length = (if i.val / 3 = j.val / 3 then 0 else 1)) := by decide

/-- No two jointly active, distinct edge labels share more than one point. -/
theorem refinements_linear (m : Mask) (e f : Edge) (he : active m e)
    (hf : active m f) (hne : e ≠ f) :
    ((vertices e).filter (vertices f).contains).length ≤ 1 := by
  have table : ∀ a b : Edge, a ≠ b → (parent a = parent b → intact a = intact b) →
      ((vertices a).filter (vertices b).contains).length ≤ 1 := by decide
  apply table _ _ hne
  intro h
  simp only [active, h] at he hf
  grind

/-- Color classes partition the edges up to order. Each vertex occurs at most
once in each class, exactly the disjointness condition for edge coloring. -/
def Colorable (m : Mask) (k : Nat) : Prop :=
  ∃ cs : List (List Edge), cs.length ≤ k ∧ cs.flatten.Perm (edges m) ∧
    ∀ c ∈ cs, (c.flatMap vertices).Nodup

def ExactIndex (m : Mask) (k : Nat) := Colorable m k ∧ ∀ j, Colorable m j → k ≤ j
end Erdos19AG23
