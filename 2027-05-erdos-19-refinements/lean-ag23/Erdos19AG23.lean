import Erdos19AG23.Geometry
import Erdos19AG23.Orbit
import Erdos19AG23.Invariance
import Erdos19AG23.Lower

/-! The intact/all-pairs chromatic index for every labeled refinement of the
affine plane of order three. Follow the checked predecessor forest to a certified root.
Transport an optimal coloring forward and any proposed coloring backward. -/
namespace Erdos19AG23
private theorem previous_step (m : Mask) (h : depth m ≠ 0) :
    depth (prev m) < depth m ∧ moveMask (generator m) (prev m).val = m.val := by
  simpa [linkOK, h] using links_valid m

theorem exact_chromatic_index (m : Mask) : ExactIndex m (indexFormula m) := by
  by_cases root : depth m = 0
  · have mem : m ∈ roots := by simpa [linkOK, root] using links_valid m
    exact ⟨roots_upper m mem, roots_lower m mem⟩
  · have ok := previous_step m root
    let s := generator m
    let p := prev m
    have bits (i : Line) : p.val.testBit i.val = m.val.testBit ((forward s).line i).val :=
      (moveMask_bits s i p.val).symm.trans (congrArg (fun x : Nat => x.testBit ((forward s).line i).val) ok.2)
    have back (i : Line) : m.val.testBit i.val = p.val.testBit ((backward s).line i).val := by
      rw [bits, inverseLine]
    have ih := exact_chromatic_index p
    rw [← formula_invariant s p m bits]
    exact ⟨(forward s).transport bits ih.1, fun j hj => ih.2 j ((backward s).transport back hj)⟩
termination_by depth m
decreasing_by exact (previous_step m root).1

#print axioms ag23_coordinates
#print axioms block_specification
#print axioms mem_edges_iff
#print axioms ag23_structure
#print axioms refinements_linear
#print axioms clique_bound
#print axioms packing_bound
#print axioms degree_bound
#print axioms roots_lower
#print axioms roots_upper
#print axioms Relabel.transport
#print axioms inverseLine
#print axioms moveMask_bits
#print axioms formula_invariant
#print axioms interval_sound
#print axioms links_valid
#print axioms exact_chromatic_index
end Erdos19AG23
