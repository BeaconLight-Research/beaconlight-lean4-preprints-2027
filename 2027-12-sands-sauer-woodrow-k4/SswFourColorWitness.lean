/-!
# Sands–Sauer–Woodrow 4-Color Counterexample on 7 Vertices

Verified witness discovered by `ssw_sat_hunt.py` (CaDiCaL 1.9.5, 0.145s).
Proves that there exists a 4-colored tournament on `Fin 7` with:
1. No self-loops and exactly one directed arc between every distinct pair of vertices;
2. No rainbow directed 3-cycle (`x -> y -> z -> x` with 3 distinct colors);
3. No monochromatic-reachability root (out-reachability): for every vertex `v : Fin 7`,
   there exists a vertex `w : Fin 7` such that for all colors `c : Fin 4`, `¬ MonoReach c v w`;
4. No monochromatic-reachability sink (in-reachability): for every vertex `v : Fin 7`,
   there exists a vertex `u : Fin 7` such that for all colors `c : Fin 4`, `¬ MonoReach c u v`.

Zero `sorry`, zero `admit`, zero `native_decide`, standard Lean 4 core axioms only.
-/

namespace SswFourColorWitness

abbrev V := Fin 7
abbrev Color := Fin 4

def arcColor (u v : V) : Option Color :=
  match u.val, v.val with
  | 0, 2 => some ⟨0, by decide⟩
  | 0, 3 => some ⟨2, by decide⟩
  | 1, 0 => some ⟨0, by decide⟩
  | 1, 3 => some ⟨1, by decide⟩
  | 2, 1 => some ⟨3, by decide⟩
  | 2, 4 => some ⟨0, by decide⟩
  | 2, 5 => some ⟨0, by decide⟩
  | 2, 6 => some ⟨3, by decide⟩
  | 3, 2 => some ⟨1, by decide⟩
  | 3, 4 => some ⟨3, by decide⟩
  | 3, 6 => some ⟨2, by decide⟩
  | 4, 0 => some ⟨2, by decide⟩
  | 4, 1 => some ⟨3, by decide⟩
  | 4, 5 => some ⟨3, by decide⟩
  | 4, 6 => some ⟨2, by decide⟩
  | 5, 0 => some ⟨1, by decide⟩
  | 5, 1 => some ⟨3, by decide⟩
  | 5, 3 => some ⟨1, by decide⟩
  | 5, 6 => some ⟨2, by decide⟩
  | 6, 0 => some ⟨3, by decide⟩
  | 6, 1 => some ⟨1, by decide⟩
  | _, _ => none

def hasArc (u v : V) (c : Color) : Prop :=
  arcColor u v = some c

instance (u v : V) (c : Color) : Decidable (hasArc u v c) :=
  inferInstanceAs (Decidable (arcColor u v = some c))

/-- Inductive monochromatic directed reachability in color `c`. -/
inductive MonoReach (c : Color) : V → V → Prop where
  | refl (v : V) : MonoReach c v v
  | step {u m v : V} : hasArc u m c → MonoReach c m v → MonoReach c u v

private def allVertices : List V :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

private def reachStep (c : Color) (prev : V → V → Bool) (u v : V) : Bool :=
  prev u v || allVertices.any (fun m => decide (arcColor u m = some c) && prev m v)

private def reachIter (c : Color) : Nat → V → V → Bool
  | 0, u, v => decide (u = v)
  | n + 1, u, v => reachStep c (reachIter c n) u v

/-- Closed boolean reachability matrix for color `c` (6 steps suffice on 7 vertices). -/
def reachBool (c : Color) (u v : V) : Bool :=
  reachIter c 6 u v

theorem no_self_loops : ∀ u : V, arcColor u u = none := by
  decide

theorem is_tournament :
    ∀ u v : V, u ≠ v →
      ((arcColor u v).isSome ∧ (arcColor v u).isNone) ∨
      ((arcColor u v).isNone ∧ (arcColor v u).isSome) := by
  decide

theorem no_rainbow_directed_triangle :
    ∀ x y z : V, ∀ c1 c2 c3 : Color,
      hasArc x y c1 → hasArc y z c2 → hasArc z x c3 →
      c1 = c2 ∨ c2 = c3 ∨ c1 = c3 := by
  decide

private theorem reachBool_refl : ∀ c : Color, ∀ v : V, reachBool c v v = true := by
  decide

private theorem reachBool_step_closed :
    ∀ c : Color, ∀ u m v : V,
      hasArc u m c → reachBool c m v = true → reachBool c u v = true := by
  decide

theorem monoReach_implies_reachBool {c : Color} {u v : V}
    (h : MonoReach c u v) : reachBool c u v = true := by
  induction h with
  | refl v => exact reachBool_refl c v
  | step hArc _ ih => exact reachBool_step_closed c _ _ _ hArc ih

private theorem every_vertex_misses_some_bool :
    ∀ v : V, ∃ w : V, ∀ c : Color, reachBool c v w = false := by
  decide

theorem no_monochromatic_root :
    ∀ v : V, ∃ w : V, ∀ c : Color, ¬ MonoReach c v w := by
  intro v
  obtain ⟨w, hw⟩ := every_vertex_misses_some_bool v
  refine ⟨w, fun c hreach => ?_⟩
  have htrue := monoReach_implies_reachBool hreach
  have hfalse := hw c
  rw [htrue] at hfalse
  contradiction

private theorem every_vertex_missed_by_some_bool :
    ∀ v : V, ∃ u : V, ∀ c : Color, reachBool c u v = false := by
  decide

theorem no_monochromatic_sink :
    ∀ v : V, ∃ u : V, ∀ c : Color, ¬ MonoReach c u v := by
  intro v
  obtain ⟨u, hu⟩ := every_vertex_missed_by_some_bool v
  refine ⟨u, fun c hreach => ?_⟩
  have htrue := monoReach_implies_reachBool hreach
  have hfalse := hu c
  rw [htrue] at hfalse
  contradiction

/-- Master theorem: 7-vertex 4-colored counterexample to Sands–Sauer–Woodrow (both out- and in-reachability). -/
theorem ssw_four_color_counterexample :
    (∀ u : V, arcColor u u = none) ∧
    (∀ u v : V, u ≠ v →
      ((arcColor u v).isSome ∧ (arcColor v u).isNone) ∨
      ((arcColor u v).isNone ∧ (arcColor v u).isSome)) ∧
    (∀ x y z : V, ∀ c1 c2 c3 : Color,
      hasArc x y c1 → hasArc y z c2 → hasArc z x c3 →
      c1 = c2 ∨ c2 = c3 ∨ c1 = c3) ∧
    (∀ v : V, ∃ w : V, ∀ c : Color, ¬ MonoReach c v w) ∧
    (∀ v : V, ∃ u : V, ∀ c : Color, ¬ MonoReach c u v) :=
  ⟨no_self_loops, is_tournament, no_rainbow_directed_triangle,
   no_monochromatic_root, no_monochromatic_sink⟩

#print axioms ssw_four_color_counterexample

end SswFourColorWitness
