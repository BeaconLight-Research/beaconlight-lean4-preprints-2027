import Erdos19AG23.Upper

/-! Sum a weight over each color class and then over the partition. An
intersecting family contributes at most one per class. Every edge uses at least two of the nine points, so each class has at most four edges. -/
namespace Erdos19AG23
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

private theorem class_length (c : List Edge) (hc : (c.flatMap vertices).Nodup) : c.length ≤ 4 := by
  have lengthBound := hc.length_le_of_subset (l₂ := List.finRange 9)
    (fun p _ => List.mem_finRange p)
  change (c.flatMap vertices).length ≤ 9 at lengthBound
  have minSize : ∀ e : Edge, 2 ≤ (vertices e).length := by decide
  have total : 2 * c.length ≤ (c.flatMap vertices).length := by
    clear hc lengthBound
    induction c with
    | nil => decide
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at *
      have := minSize e
      omega
  omega

theorem packing_bound (h : Colorable m k) : (edges m).length ≤ k*4 := by
  have eqLen (c : List Edge) : weight (fun _ => 1) c = c.length := by
    induction c with
    | nil => rfl
    | cons a as ih => simp [weight] at *; omega
  rw [← eqLen]
  apply partition_bound _ _ _ h
  intro c hc
  rw [eqLen]
  exact class_length c hc

theorem degree_bound (p : Point) (h : Colorable m k) :
    weight (indicator (fun e => (vertices e).contains p)) (edges m) ≤ k :=
  clique_bound _ (fun _ _ ha hb => ⟨p, by simpa using ha, by simpa using hb⟩) h
/-- Check a weight budget by extending a matching with each positive-weight
edge disjoint from its used points. At most four extensions are possible. -/
private def checkCap (w : Edge → Nat) (choices : List Edge) :
    Nat → Nat → List Point → Bool
  | 0, _, _ => true
  | n+1, budget, used => choices.all fun e =>
      if (vertices e).any used.contains then true
      else w e ≤ budget && checkCap w choices n (budget - w e) (vertices e ++ used)

private theorem cap_sound {w : Edge → Nat} {choices : List Edge}
    (cover : ∀ e, w e ≠ 0 → e ∈ choices) (c : List Edge) (n budget : Nat)
    (used : List Point) (len : c.length ≤ n) (hc : (c.flatMap vertices ++ used).Nodup)
    (ok : checkCap w choices n budget used) : weight w c ≤ budget := by
  induction c generalizing n budget used with
  | nil => simp [weight]
  | cons e es ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      have len' : es.length ≤ n := by simpa using len
      have H := List.nodup_append.mp (show ((vertices e) ++ (es.flatMap vertices ++ used)).Nodup
        by simpa [List.append_assoc] using hc)
      by_cases zero : w e = 0
      · have tail := ih (n+1) budget used (by omega) H.2.1 ok
        simpa [weight, zero] using tail
      · have allowed : (vertices e).any used.contains = false := by
          apply Bool.eq_false_iff.mpr
          intro bad
          obtain ⟨p,hp,hq⟩ := List.any_eq_true.mp bad
          exact H.2.2 p hp p (List.mem_append_right _ (by simpa using hq)) rfl
        have step := List.all_eq_true.mp ok e (cover e zero)
        simp [allowed] at step
        have rearranged : (es.flatMap vertices ++ (vertices e ++ used)).Nodup := by
          rw [← List.append_assoc]
          exact (((List.perm_append_comm).append_right used).nodup_iff).mp
            (by simpa using hc)
        have tail := ih n (budget - w e) (vertices e ++ used) len' rearranged step.2
        simp only [weight, List.map_cons, List.sum_cons] at tail ⊢
        omega

/-- The two lists specify weights one and two. The checker visits every
ordered matching of positive-weight edges up to the maximum size four. -/
private def certWeight (ones twos : List Edge) (e : Edge) :=
  if twos.contains e then 2 else if ones.contains e then 1 else 0

private theorem weighted_bound (m : Mask) (ones twos : List Edge) (b : Nat)
    (ok : checkCap (certWeight ones twos) (ones ++ twos) 4 b [])
    (h : Colorable m k) : weight (certWeight ones twos) (edges m) ≤ k*b := by
  apply partition_bound _ _ _ h
  intro c hc
  apply cap_sound (choices := ones ++ twos) _ c 4 b [] (class_length c hc) (by simpa) ok
  intro e he
  by_cases ht : e ∈ twos
  · simp [ht]
  · by_cases ho : e ∈ ones
    · simp [ho]
    · simp [certWeight, ht, ho] at he

private theorem exceptional1 (h : Colorable 1 k) : indexFormula 1 ≤ k := by
  let ones : List Edge := [4, 12, 16, 20, 24, 28, 32, 36, 40, 44]
  let twos : List Edge := [1, 2, 3]
  have bound := weighted_bound 1 ones twos 3 (by dsimp only [ones, twos]; decide) h
  have total : weight (certWeight ones twos) (edges 1) = 16 := by dsimp only [ones, twos]; decide
  rw [total] at bound
  change 6 ≤ k
  omega

private theorem exceptional3 (h : Colorable 3 k) : indexFormula 3 ≤ k := by
  let ones : List Edge := [8, 12, 16, 20, 24, 28, 32, 36, 40, 44]
  let twos : List Edge := [1, 2, 3]
  have bound := weighted_bound 3 ones twos 3 (by dsimp only [ones, twos]; decide) h
  have total : weight (certWeight ones twos) (edges 3) = 16 := by dsimp only [ones, twos]; decide
  rw [total] at bound
  change 6 ≤ k
  omega

private theorem exceptional78 (h : Colorable 78 k) : indexFormula 78 ≤ k := by
  let ones : List Edge := [5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 20, 26, 25, 27, 28, 32, 36, 40, 44]
  let twos : List Edge := []
  have bound := weighted_bound 78 ones twos 3 (by dsimp only [ones, twos]; decide) h
  have total : weight (certWeight ones twos) (edges 78) = 19 := by dsimp only [ones, twos]; decide
  rw [total] at bound
  change 7 ≤ k
  omega

private theorem exceptional750 (h : Colorable 750 k) : indexFormula 750 ≤ k := by
  let ones : List Edge := [0, 5, 7, 9, 11, 13, 15, 16, 23, 21, 25, 27, 29, 31, 32, 40]
  let twos : List Edge := [6, 10, 14, 22, 26, 30, 37, 38, 39, 44]
  have bound := weighted_bound 750 ones twos 5 (by dsimp only [ones, twos]; decide) h
  have total : weight (certWeight ones twos) (edges 750) = 36 := by dsimp only [ones, twos]; decide
  rw [total] at bound
  change 8 ≤ k
  omega

/-- At every remaining representative, one point degree or the cardinality
bound already attains the claimed value. -/
private def hasObstruction (m : Mask) : Bool :=
  decide ( m = 1 ∨ m = 3 ∨ m = 78 ∨ m = 750 ∨
      indexFormula m ≤ ((edges m).length + 3) / 4 ∨
      ∃ p : Point, indexFormula m ≤ weight (indicator (fun e => (vertices e).contains p)) (edges m))

private theorem root_obstructions : roots.all hasObstruction := by decide

theorem roots_lower (m : Mask) (hm : m ∈ roots) (k : Nat) (h : Colorable m k) :
    indexFormula m ≤ k := by
  have checked := of_decide_eq_true (List.all_eq_true.mp root_obstructions m hm : hasObstruction m = true)
  rcases checked with rfl | rfl | rfl | rfl | cap | ⟨p, hp⟩
  · exact exceptional1 h
  · exact exceptional3 h
  · exact exceptional78 h
  · exact exceptional750 h
  · have := packing_bound h
    omega
  · exact Nat.le_trans hp (degree_bound p h)

end Erdos19AG23
