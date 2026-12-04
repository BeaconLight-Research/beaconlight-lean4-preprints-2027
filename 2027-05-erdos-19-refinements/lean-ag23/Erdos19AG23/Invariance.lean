import Erdos19AG23.Generators
import Erdos19AG23.Index

namespace Erdos19AG23
set_option maxRecDepth 10000
private theorem counts (g : Relabel) (a b : Line → Bool)
    (h : ∀ i, a i = b (g.line i)) :
    ((List.finRange 12).filter a).length = ((List.finRange 12).filter b).length := by
  have eq : a = b ∘ g.line := funext h
  rw [eq, ← List.countP_eq_length_filter, ← List.countP_map, ← List.countP_eq_length_filter]
  exact g.lines.countP_eq _

theorem formula_invariant (s : Bool) (m n : Mask)
    (bits : ∀ i : Line, m.val.testBit i.val = n.val.testBit ((forward s).line i).val) :
    indexFormula m = indexFormula n := by
  let g := forward s
  have inc : ∀ (s : Bool) (p : Point) (i : Line), (linePoints i).contains p =
      (linePoints ((forward s).line i)).contains ((forward s).point p) := by decide
  have ps : ∀ s : Bool, ((List.finRange 9).map (forward s).point).Perm (List.finRange 9) := by decide
  have t : splitCount m = splitCount n := counts g _ _ bits
  have deg (p : Point) : degreeAt m p = degreeAt n (g.point p) := by
    unfold degreeAt
    rw [counts g _ (fun i => n.val.testBit i.val && (linePoints i).contains (g.point p))
      (fun i => by rw [bits, inc s p i])]
  have perm : ((List.finRange 9).map (degreeAt m)).Perm ((List.finRange 9).map (degreeAt n)) := by
    have eq : degreeAt m = degreeAt n ∘ g.point := funext deg
    rw [eq, ← List.map_map]
    exact (ps s).map _
  simp only [indexFormula, degrees, exceptional, t]
  rw [perm.foldl_eq' (f := max) (by intros; omega) 0, perm.count_eq 6, perm.count_eq 4]
  rfl
end Erdos19AG23
