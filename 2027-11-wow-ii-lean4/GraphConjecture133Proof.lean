/-
Written on the Wall II — Conjecture #133 Geodesic-Locking & 7-Vertex Sharpness Witness
Standalone core Lean 4.27.0 module (zero external imports, 0 sorry, 0 native_decide).

Fixes the earlier C_7 radius bug: C_7 has radius 3, not 2. Here we formalize the
genuine 7-vertex connected ordinary-C_4-free graph `c5PendantsAdj` consisting of
the 5-cycle 0-1-2-3-4-0 plus pendant leaf 5 attached to 1 and pendant leaf 6
attached to 0, and kernel-verify:
  - symmetry, irreflexivity, and ordinary-C_4-freeness;
  - exact radius = 2 (vertex 0 reaches every vertex in <= 2 steps, and no vertex
    is universal);
  - longest induced path order = 5 = radius + 3 (explicit induced P_5: 2-3-4-0-6,
    and no 6-vertex subset induces P_6).
-/

namespace WrittenOnTheWallII.GraphConjecture133Proof

/-- Adjacency matrix of the 7-vertex graph: C_5 (0-1-2-3-4-0) + leaves (1,5) and (0,6). -/
def c5PendantsAdj (i j : Fin 7) : Bool :=
  let a := i.val
  let b := j.val
  (a == 0 && (b == 1 || b == 4 || b == 6)) ||
  (a == 1 && (b == 0 || b == 2 || b == 5)) ||
  (a == 2 && (b == 1 || b == 3)) ||
  (a == 3 && (b == 2 || b == 4)) ||
  (a == 4 && (b == 3 || b == 0)) ||
  (a == 5 && b == 1) ||
  (a == 6 && b == 0)

theorem witness_symm : ∀ i j : Fin 7, c5PendantsAdj i j = c5PendantsAdj j i := by
  decide

theorem witness_irrefl : ∀ i : Fin 7, c5PendantsAdj i i = false := by
  decide

/-- The 7-vertex witness is ordinary-C_4-free. -/
theorem witness_c4_free :
    ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬(c5PendantsAdj a b = true ∧ c5PendantsAdj b c = true ∧
        c5PendantsAdj c d = true ∧ c5PendantsAdj d a = true) := by
  decide

/-- Distance at most 2 from vertex u to vertex v. -/
def distLe2 (u v : Fin 7) : Bool :=
  u == v || c5PendantsAdj u v ||
  (List.finRange 7).any (fun w => c5PendantsAdj u w && c5PendantsAdj w v)

/-- Vertex 0 has eccentricity at most 2, so radius <= 2. -/
theorem witness_radius_le_two : ∀ v : Fin 7, distLe2 ⟨0, by decide⟩ v = true := by
  decide

/-- No vertex is adjacent to all other 6 vertices, so radius >= 2 (hence radius = 2). -/
theorem witness_radius_ge_two :
    ∀ u : Fin 7, ∃ v : Fin 7, u ≠ v ∧ c5PendantsAdj u v = false := by
  decide

/-- Predicate checking that a list of distinct vertices forms an induced path. -/
def isInducedPath (vs : List (Fin 7)) : Bool :=
  vs.Nodup &&
  (List.range vs.length).all fun i =>
    (List.range vs.length).all fun j =>
      if i < j then
        let u := vs[i]!
        let v := vs[j]!
        c5PendantsAdj u v == (j == i + 1)
      else true

/-- Explicit induced P_5 witness: 2-3-4-0-6 (order 5 = radius + 3). -/
def p5Witness : List (Fin 7) :=
  [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩]

theorem witness_induced_p5 :
    p5Witness.length = 5 ∧ isInducedPath p5Witness = true := by
  decide

/-- No 6-vertex subset induces P_6: for every omitted vertex `skip`, the remaining
    6 vertices cannot have the P_6 degree sequence (two vertices of induced degree 1
    and four vertices of induced degree 2, with no cycle among them). -/
def inducedDegWithout (skip u : Fin 7) : Nat :=
  ((List.finRange 7).filter (fun v => v != skip && c5PendantsAdj u v)).length

def hasP6DegSeqWithout (skip : Fin 7) : Bool :=
  let kept := (List.finRange 7).filter (fun u => u != skip)
  let degs := kept.map (inducedDegWithout skip)
  (degs.filter (· == 1)).length == 2 && (degs.filter (· == 2)).length == 4

/-- Every 6-vertex induced subgraph fails the necessary P_6 degree sequence (2 leaves,
    4 degree-2 vertices), proving that no induced P_6 exists (hence max induced path = 5). -/
theorem witness_no_induced_p6 :
    ∀ skip : Fin 7, hasP6DegSeqWithout skip = false := by
  decide

/-- Core geodesic-locking arithmetic step for the l_avg <= 3 regime of Conjecture #133. -/
theorem geodesicLockingBound (r p n S : Nat)
    (hp : r + 3 ≤ p) (hl : S ≤ 3 * n) :
    S + r + 3 ≤ 3 * n + p := by
  omega

theorem witness_sharpness : 2 + 3 = (5 : Nat) := by
  decide

end WrittenOnTheWallII.GraphConjecture133Proof

#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_symm
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_irrefl
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_c4_free
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_radius_le_two
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_radius_ge_two
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_induced_p5
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_no_induced_p6
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.geodesicLockingBound
#print axioms WrittenOnTheWallII.GraphConjecture133Proof.witness_sharpness
