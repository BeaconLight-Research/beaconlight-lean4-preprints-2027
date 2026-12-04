import Std

/-! The thirteen translates of the Singer difference set give the cyclic model
of PG(2,3). Edge number 7i denotes line i. Its next six numbers denote the
six unordered pairs in that line. A set bit selects all six pairs. -/
namespace Erdos19
abbrev Point := Fin 13
abbrev Line := Fin 13
abbrev Edge := Fin 91
abbrev Mask := Fin 8192

def linePoints (i : Line) : List Point := [i, i+1, i+3, i+9]
def parent (e : Edge) : Line := ⟨e.val / 7, by have := e.isLt; omega⟩
def intact (e : Edge) : Bool := e.val % 7 == 0
def vertices (e : Edge) : List Point :=
  let i := parent e
  match e.val % 7 with
  | 0 => linePoints i
  | 1 => [i,i+1]
  | 2 => [i,i+3]
  | 3 => [i,i+9]
  | 4 => [i+1,i+3]
  | 5 => [i+1,i+9]
  | _ => [i+3,i+9]
def active (m : Mask) (e : Edge) : Bool :=
  m.val.testBit (parent e).val != intact e
def label (i : Line) (j : Fin 7) : Edge := ⟨7*i.val+j.val, by have := i.isLt; have := j.isLt; omega⟩
def block (i : Line) (split : Bool) : List Edge :=
  if split then [label i 1,label i 2,label i 3,label i 4,label i 5,label i 6] else [label i 0]
def edges (m : Mask) := (List.finRange 13).flatMap (fun i => block i (m.val.testBit i.val))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem pg23_structure :
    (∀ i : Line, (linePoints i).Nodup ∧ (linePoints i).length = 4) ∧
    (∀ p : Point, ((List.finRange 13).filter (fun i => (linePoints i).contains p)).length = 4) ∧
    (∀ p q : Point, p ≠ q →
      ((List.finRange 13).filter (fun i => (linePoints i).contains p && (linePoints i).contains q)).length = 1) ∧
    (∀ i j : Line, i ≠ j →
      ((linePoints i).filter (linePoints j).contains).length = 1) := by decide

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
end Erdos19
