import Erdos19.Plane

/-! Sum a weight over each color class and then over the partition. An
intersecting family contributes at most one per class. Counting half the
number of incident vertices gives at most six per class on thirteen points. -/
namespace Erdos19
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def weight (w : Edge → Nat) (es : List Edge) := (es.map w).sum

private theorem partition_bound (w : Edge → Nat) (b : Nat)
    (cap : ∀ c : List Edge, (c.flatMap vertices).Nodup → weight w c ≤ b)
    (h : Colorable m k) : weight w (edges m) ≤ k*b := by
  obtain ⟨cs, hn, hp, hc⟩ := h
  change ((edges m).map w).sum ≤ _
  rw [← (hp.map w).sum_nat]
  apply Nat.le_trans _ (Nat.mul_le_mul_right b hn)
  clear hn hp
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.length_cons, Nat.succ_mul]
    have h₁ := cap c (hc c (by simp))
    have h₂ := ih (fun a ha => hc a (by simp [ha]))
    unfold weight at h₁
    omega

def indicator (s : Edge → Bool) (e : Edge) : Nat := if s e then 1 else 0

theorem clique_bound (s : Edge → Bool)
    (meet : ∀ a b, s a → s b → ∃ p, p ∈ vertices a ∧ p ∈ vertices b)
    (h : Colorable m k) : weight (indicator s) (edges m) ≤ k := by
  simpa using partition_bound (m := m) (k := k) (indicator s) 1 (by
    intro c hc
    induction c with
    | nil => simp [weight]
    | cons e es ih =>
      simp only [List.flatMap_cons, List.nodup_append] at hc
      have tail := ih hc.2.1
      by_cases he : s e
      · have zero : ∀ a ∈ es, indicator s a = 0 := by
          intro a ha
          unfold indicator
          split
          next hs =>
            obtain ⟨p,hp,hq⟩ := meet e a he hs
            exact False.elim (hc.2.2 p hp p (List.mem_flatMap.mpr ⟨a,ha,hq⟩) rfl)
          next => rfl
        have z : (es.map (indicator s)).sum = 0 := by
          clear hc tail ih
          induction es with
          | nil => rfl
          | cons a es ih => simp [zero a (by simp), ih (fun x hx => zero x (by simp [hx]))]
        simp [weight, indicator, he] at z ⊢
        omega
      · simpa [weight, indicator, he] using tail) h

def halfSize (e : Edge) := (vertices e).length / 2

theorem packing_bound (h : Colorable m k) : weight halfSize (edges m) ≤ k*6 := by
  apply partition_bound _ _ _ h
  intro c hc
  have lengthBound := hc.length_le_of_subset (l₂ := List.finRange 13)
    (fun p _ => List.mem_finRange p)
  change (c.flatMap vertices).length ≤ 13 at lengthBound
  have evenSize : ∀ e : Edge, (vertices e).length = 2*halfSize e := by decide
  have total : (c.flatMap vertices).length = 2*weight halfSize c := by
    clear hc lengthBound
    induction c with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, weight, List.map_cons, List.sum_cons] at *
      rw [evenSize, ih]
      omega
  omega

theorem intact_bound (h : Colorable m k) : weight (indicator intact) (edges m) ≤ k :=
  clique_bound intact (by decide) h

theorem degree_bound (p : Point) (h : Colorable m k) :
    weight (indicator (fun e => (vertices e).contains p)) (edges m) ≤ k :=
  clique_bound _ (fun _ _ ha hb => ⟨p, by simpa using ha, by simpa using hb⟩) h
end Erdos19
