import Erdos19AG23.Plane

/-! Relabel every edge and vertex of every color class. Local block
permutations reassemble to a permutation of the whole refinement. -/
namespace Erdos19AG23
set_option maxRecDepth 10000
set_option maxHeartbeats 0
structure Relabel where
  point : Point → Point
  line : Line → Line
  edge : Edge → Edge
  inj : ∀ p q, point p = point q → p = q
  lines : ((List.finRange 12).map line).Perm (List.finRange 12)
  incidence : ∀ e, ((vertices e).map point).Perm (vertices (edge e))
  blocks : ∀ i b, ((block i b).map edge).Perm (block (line i) b)

private theorem permBlocks (xs : List α) (a b : α → List β)
    (h : ∀ x, (a x).Perm (b x)) : (xs.flatMap a).Perm (xs.flatMap b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (h x).append ih

theorem Relabel.transport (g : Relabel)
    (bits : ∀ i : Line, m.val.testBit i.val = n.val.testBit (g.line i).val)
    (h : Colorable m k) : Colorable n k := by
  obtain ⟨cs, hn, hp, hc⟩ := h
  refine ⟨cs.map (List.map g.edge), by simpa using hn, ?_, ?_⟩
  · rw [← List.map_flatten]
    apply (hp.map _).trans
    unfold edges
    rw [List.map_flatMap]
    apply (permBlocks _ _ (fun i => block (g.line i) (n.val.testBit (g.line i).val)) ?_).trans
    · simpa only [List.flatMap_map] using
        g.lines.flatMap_right (fun i => block i (n.val.testBit i.val))
    · intro i
      rw [bits]
      exact g.blocks _ _
  · intro c hmem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
    rw [List.flatMap_map]
    apply (permBlocks d _ _ g.incidence).nodup
    rw [← List.map_flatMap]
    apply List.pairwise_map.mpr
    exact (hc d hd).imp (fun h₀ h₁ => h₀ (g.inj _ _ h₁))
end Erdos19AG23
