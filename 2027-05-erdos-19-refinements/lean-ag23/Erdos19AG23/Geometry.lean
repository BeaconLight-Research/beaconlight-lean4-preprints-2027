import Erdos19AG23.Plane

/-! Read each point as a pair of residues modulo three. The coordinates
exhibit the four directions explicitly. Splitting one of their lines
gives exactly one block for each distinct pair of its points. -/
namespace Erdos19AG23

set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 1024

def coordinate (p : Point) : Fin 3 × Fin 3 :=
  (⟨p.val % 3, by omega⟩, ⟨p.val / 3, by have := p.isLt; omega⟩)

def onAffineLine (i : Line) (xy : Fin 3 × Fin 3) : Bool :=
  let intercept : Fin 3 := ⟨i.val % 3, by omega⟩
  if i.val / 3 = 3 then xy.1 == intercept
  else xy.2 == (Fin.ofNat 3 (i.val / 3)) * xy.1 + intercept

theorem ag23_coordinates :
    (∀ x y : Fin 3, ∃ p, coordinate p = (x,y)) ∧
    (∀ p q, coordinate p = coordinate q → p = q) ∧
    (∀ i p, p ∈ linePoints i ↔ onAffineLine i (coordinate p)) := by decide

theorem block_specification : ∀ i : Line,
    (block i false).map vertices = [linePoints i] ∧
    (block i true).length = 3 ∧
    (∀ e ∈ block i true, (vertices e).length = 2 ∧ (vertices e).Nodup ∧
       ∀ p ∈ vertices e, p ∈ linePoints i) ∧
    (∀ p q : Point, p ∈ linePoints i → q ∈ linePoints i → p ≠ q →
      ((block i true).filter (fun e => (vertices e).contains p && (vertices e).contains q)).length = 1) := by decide

theorem mem_edges_iff (m : Mask) (e : Edge) : e ∈ edges m ↔ active m e := by
  have tab : ∀ (i : Line) (b : Bool) (a : Edge),
      a ∈ block i b ↔ parent a = i ∧ (b != intact a) = true := by decide
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, tab, active]
  exact ⟨fun ⟨_, hi, hb⟩ => hi ▸ hb, fun h => ⟨_, rfl, h⟩⟩
end Erdos19AG23
