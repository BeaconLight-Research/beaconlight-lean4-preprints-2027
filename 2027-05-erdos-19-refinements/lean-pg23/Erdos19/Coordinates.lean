import Erdos19.Plane

/-! Identify the cyclic incidence table with the homogeneous-coordinate
model. A nonzero triple over the field with three elements represents its
projective class uniquely when its first nonzero entry is one. -/
namespace Erdos19
abbrev Triple := Fin 3 × Fin 3 × Fin 3
def normalized (v : Triple) : Bool :=
  v.1 == 1 || (v.1 == 0 && (v.2.1 == 1 || (v.2.1 == 0 && v.2.2 == 1)))

def coordinate (p : Point) : Triple :=
  (#[(1,0,0),(1,2,2),(1,1,2),(0,1,1),(1,0,2),(1,0,1),(1,1,0),
     (0,0,1),(0,1,2),(1,1,1),(0,1,0),(1,2,0),(1,2,1)] : Array Triple)[p.val]!

def covector (i : Line) : Triple :=
  (#[(0,1,2),(1,0,1),(1,1,2),(1,2,1),(0,1,0),(1,2,2),(1,2,0),
     (1,0,0),(1,1,1),(1,0,2),(0,0,1),(1,1,0),(0,1,1)] : Array Triple)[i.val]!

def dot (a b : Triple) : Fin 3 := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

set_option maxRecDepth 10000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 0
theorem pg23_coordinates :
    (∀ x y z : Fin 3, (normalized (x,y,z) ↔ ∃ p, coordinate p = (x,y,z)) ∧
                   (normalized (x,y,z) ↔ ∃ i, covector i = (x,y,z))) ∧
    (∀ p q, coordinate p = coordinate q → p = q) ∧
    (∀ i j, covector i = covector j → i = j) ∧
    (∀ i p, p ∈ linePoints i ↔ dot (covector i) (coordinate p) = 0) := by decide

theorem block_specification : ∀ i : Line,
    (block i false).map vertices = [linePoints i] ∧
    (block i true).length = 6 ∧
    (∀ e ∈ block i true, (vertices e).length = 2 ∧ (vertices e).Nodup ∧
       ∀ p ∈ vertices e, p ∈ linePoints i) ∧
    (∀ p q : Point, p ∈ linePoints i → q ∈ linePoints i → p ≠ q →
      ((block i true).filter (fun e => (vertices e).contains p && (vertices e).contains q)).length = 1) := by decide

theorem mem_edges_iff (m : Mask) (e : Edge) : e ∈ edges m ↔ active m e := by
  have tab : ∀ (i : Line) (b : Bool) (a : Edge),
      a ∈ block i b ↔ parent a = i ∧ (b != intact a) = true := by decide
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, tab, active]
  exact ⟨fun ⟨_, hi, hb⟩ => hi ▸ hb, fun h => ⟨_, rfl, h⟩⟩
end Erdos19
