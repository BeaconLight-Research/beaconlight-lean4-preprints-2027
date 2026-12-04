import Mathlib

/-!
# Higher-Dimensional Simplex Generalized-Weighing Antiprisms and Orthogonal Direct-Sum Spherical Codes

Formal verification in Lean 4 of 21 strict spherical-code improvements over the
December 1, 2026 pre-Borisov snapshot of Henry Cohn's Table of Spherical Codes
(`spherical-codes.org`) across `S^25` through `S^31` (live audit December 4, 2026:
7 standing world records at `(26, 72..74)` and `(30, 83..86)`, combining with the
9 standing base records in `TammesRound10Records.lean` for 16 standing records total;
14 pre-Borisov historical improvements subsequently superseded by Vadim Borisov (2026)
at `(27, 75..76)`, `(31, 78..80)`, `(31, 87..90)`, `(32, 80..82)`, `(32, 90)`, `(32, 92)`):
1. The universal `m`-simplex generalized-weighing antiprism contact formula
   `t*(m, s) = (2*m*sqrt(s) - 1) / (4*m^2*s - 1) = 1 / (2*m*sqrt(s) + 1)`
   satisfying `(4*m^2*s - 1) * t^2 + 2*t - 1 = 0`, together with the rational-Gram
   subsequence `s = r^2 => t* = 1 / (2*m*r + 1)`.
2. The general orthogonal direct-sum lift theorem `X (+) O_r`: any spherical code on `S^(d-1)`
   of size `N` with maximum inner product `<= t` (`t >= 0`) lifts to a spherical code on
   `S^(d+r-1)` of size `N + 2*r` (and any subcode of size `N' <= N + 2*r`) with the same bound `t`.
3. The general `m = 3` regular-tetrahedron antiprism theorem over `Z_4 < O(3)`, instantiated
   at the explicit Paley generalized weighing matrix `GW(10, 9; Z_4)` over `F_9`, producing a
   rational-Gram `80`-point spherical code on `S^30` (`d = 31`) with exact `t* = 1/19`,
   and certifying records at `(31, 78..80)` and `(32, 80..82)` via `(+) O_1`.
4. The `m = 2` complex Butson-3 / Paley-3 triangle antiprism theorem embedded isometrically
   into `R^(2k+1)`, instantiated at:
   - the Kronecker product `CW(15, 12) = F_3 (x) CW(5, 4)` (`(31, 89..90)` and `(32, 92)`),
   - the 2-circulant `BH(12, 3)` (`(26, 72..74)` and `(27, 75..76)` via `(+) O_1, O_2`),
   - the Paley-3 `CW(14, 13)` (`(30, 83..86)`, `(31, 87..88)`, `(32, 90)` via `(+) O_1..O_3`).
-/

namespace TammesRound11Records

/-! ## 1. Universal `m`-Simplex Antiprism Formula -/

/-- Exact contact parameter `t*(m, s) = (2*m*sqrt(s) - 1) / (4*m^2*s - 1)`. -/
noncomputable def tStarSimplex (m s : ℝ) : ℝ :=
  (2 * m * Real.sqrt s - 1) / (4 * m ^ 2 * s - 1)

theorem tStarSimplex_eq_inv {m s : ℝ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    tStarSimplex m s = 1 / (2 * m * Real.sqrt s + 1) := by
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hd1 : 4 * m ^ 2 * s - 1 ≠ 0 := by nlinarith
  have hd2 : 2 * m * Real.sqrt s + 1 ≠ 0 := by nlinarith
  unfold tStarSimplex
  rw [div_eq_div_iff hd1 hd2]
  nlinarith

theorem tStarSimplex_pos {m s : ℝ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    0 < tStarSimplex m s := by
  rw [tStarSimplex_eq_inv hm hs]
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hd : 0 < 2 * m * Real.sqrt s + 1 := by nlinarith
  exact div_pos one_pos hd

theorem tStarSimplex_lt_one {m s : ℝ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    tStarSimplex m s < 1 := by
  rw [tStarSimplex_eq_inv hm hs]
  have hge : 1 ≤ Real.sqrt s := by
    have : Real.sqrt 1 ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
    simpa using this
  have hd : 0 < 2 * m * Real.sqrt s + 1 := by nlinarith
  rw [div_lt_one hd]
  nlinarith

theorem tStarSimplex_quadratic {m s : ℝ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    (4 * m ^ 2 * s - 1) * (tStarSimplex m s) ^ 2 + 2 * tStarSimplex m s - 1 = 0 := by
  have hinv := tStarSimplex_eq_inv hm hs
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hd : 2 * m * Real.sqrt s + 1 ≠ 0 := by nlinarith
  rw [hinv]
  field_simp [hd]
  nlinarith

theorem tStarSimplex_balance {m s : ℝ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    (1 - tStarSimplex m s) / (m * Real.sqrt s) - tStarSimplex m s = tStarSimplex m s := by
  have hinv := tStarSimplex_eq_inv hm hs
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hd1 : m * Real.sqrt s ≠ 0 := by nlinarith
  have hd2 : 2 * m * Real.sqrt s + 1 ≠ 0 := by nlinarith
  rw [hinv]
  field_simp [hd1, hd2]
  ring

theorem tStarSimplex_rational_sq {m r : ℝ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    tStarSimplex m (r ^ 2) = 1 / (2 * m * r + 1) := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  rw [tStarSimplex_eq_inv hm hr2, Real.sqrt_sq (by linarith)]

theorem tStarSimplex_3_9 : tStarSimplex 3 9 = (1 / 19 : ℝ) := by
  have h := tStarSimplex_rational_sq (m := 3) (r := 3) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem tStarSimplex_2_12 : tStarSimplex 2 12 = (8 * Real.sqrt 3 - 1) / 191 := by
  unfold tStarSimplex
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12]
  ring

theorem tStarSimplex_2_13 : tStarSimplex 2 13 = (4 * Real.sqrt 13 - 1) / 207 := by
  unfold tStarSimplex
  norm_num

/-! ## 2. Euclidean Spherical Codes and Orthogonal Direct-Sum Lift `X (+) O_r` -/

/-- Standard Euclidean inner product on `R^d`. -/
def eucDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

lemma eucDot_symm {d : ℕ} (u v : Fin d → ℝ) : eucDot u v = eucDot v u := by
  unfold eucDot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- An `N`-point spherical code on `S^(d-1)` in `R^d` with maximum distinct inner product `<= t`. -/
def IsSphericalCode (d N : ℕ) (t : ℝ) (X : Fin N → Fin d → ℝ) : Prop :=
  (∀ i, eucDot (X i) (X i) = 1) ∧
  (∀ i j, i ≠ j → eucDot (X i) (X j) ≤ t)

/-- Index set for the orthogonal direct sum `X (+) O_r`: `N` base points plus `2*r` orthoplex points. -/
abbrev LiftIdx (N r : ℕ) := Fin N ⊕ (Fin r × Bool)

lemma card_liftIdx (N r : ℕ) : Fintype.card (LiftIdx N r) = N + 2 * r := by
  simp [LiftIdx]
  ring

/-- Vectors of the orthogonal direct sum `X (+) O_r` in `R^(d+r)`. -/
def orthoplexLiftVec {d N : ℕ} (r : ℕ) (X : Fin N → Fin d → ℝ) :
    LiftIdx N r → (Fin (d + r) → ℝ)
  | Sum.inl i => fun c => if h : (c : ℕ) < d then X i ⟨c, h⟩ else 0
  | Sum.inr (j, b) => fun c => if (c : ℕ) = d + (j : ℕ) then (if b then -1 else 1) else 0

private lemma orthoplexLiftVec_inl_castAdd {d N r : ℕ} (X : Fin N → Fin d → ℝ)
    (i : Fin N) (c : Fin d) :
    orthoplexLiftVec r X (Sum.inl i) (Fin.castAdd r c) = X i c := by
  simp [orthoplexLiftVec, c.isLt]

private lemma orthoplexLiftVec_inl_natAdd {d N r : ℕ} (X : Fin N → Fin d → ℝ)
    (i : Fin N) (c : Fin r) :
    orthoplexLiftVec r X (Sum.inl i) (Fin.natAdd d c) = 0 := by
  simp [orthoplexLiftVec]

private lemma orthoplexLiftVec_inr_castAdd {d N r : ℕ} (X : Fin N → Fin d → ℝ)
    (j : Fin r) (b : Bool) (c : Fin d) :
    orthoplexLiftVec r X (Sum.inr (j, b)) (Fin.castAdd r c) = 0 := by
  have hne : (c : ℕ) ≠ d + (j : ℕ) := by omega
  simp [orthoplexLiftVec, hne]

private lemma orthoplexLiftVec_inr_natAdd {d N r : ℕ} (X : Fin N → Fin d → ℝ)
    (j : Fin r) (b : Bool) (c : Fin r) :
    orthoplexLiftVec r X (Sum.inr (j, b)) (Fin.natAdd d c) =
      if c = j then (if b then -1 else 1) else 0 := by
  simp only [orthoplexLiftVec, Fin.val_natAdd]
  by_cases h : c = j
  · subst h; simp
  · have h' : (c : ℕ) ≠ (j : ℕ) := fun hc => h (Fin.ext hc)
    simp [h, h']

/-- General orthogonal direct-sum lift theorem: `X (+) O_r` and every subcode of size
`N' <= N + 2*r` inherit the exact same inner-product bound `t` whenever `0 <= t`. -/
theorem sphericalCode_orthoplex_lift {d N r N' : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {X : Fin N → Fin d → ℝ} (hX : IsSphericalCode d N t X) (hN' : N' ≤ N + 2 * r) :
    ∃ Y : Fin N' → Fin (d + r) → ℝ, IsSphericalCode (d + r) N' t Y := by
  have hcard : Fintype.card (Fin N') ≤ Fintype.card (LiftIdx N r) := by
    rw [Fintype.card_fin, card_liftIdx]
    exact hN'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => orthoplexLiftVec r X (e i), ?_, ?_⟩
  · intro idx
    dsimp only
    cases h : e idx with
    | inl i =>
      unfold eucDot
      rw [Fin.sum_univ_add]
      simp [orthoplexLiftVec_inl_castAdd, orthoplexLiftVec_inl_natAdd]
      exact hX.1 i
    | inr jb =>
      rcases jb with ⟨j, b⟩
      unfold eucDot
      rw [Fin.sum_univ_add]
      simp only [orthoplexLiftVec_inr_castAdd, orthoplexLiftVec_inr_natAdd, mul_zero,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · cases b <;> norm_num
      · intro c _ hcj; simp [hcj]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · intro idx1 idx2 hne
    dsimp only
    have hene : e idx1 ≠ e idx2 := fun h => hne (e.injective h)
    cases h1 : e idx1 with
    | inl i1 =>
      cases h2 : e idx2 with
      | inl i2 =>
        have hi : i1 ≠ i2 := fun h => hene (by rw [h1, h2, h])
        unfold eucDot
        rw [Fin.sum_univ_add]
        simp [orthoplexLiftVec_inl_castAdd, orthoplexLiftVec_inl_natAdd]
        exact hX.2 i1 i2 hi
      | inr jb2 =>
        rcases jb2 with ⟨j2, b2⟩
        unfold eucDot
        rw [Fin.sum_univ_add]
        simp [orthoplexLiftVec_inl_castAdd, orthoplexLiftVec_inl_natAdd,
          orthoplexLiftVec_inr_castAdd, orthoplexLiftVec_inr_natAdd, ht]
    | inr jb1 =>
      rcases jb1 with ⟨j1, b1⟩
      cases h2 : e idx2 with
      | inl i2 =>
        unfold eucDot
        rw [Fin.sum_univ_add]
        simp [orthoplexLiftVec_inl_castAdd, orthoplexLiftVec_inl_natAdd,
          orthoplexLiftVec_inr_castAdd, orthoplexLiftVec_inr_natAdd, ht]
      | inr jb2 =>
        rcases jb2 with ⟨j2, b2⟩
        unfold eucDot
        rw [Fin.sum_univ_add]
        simp only [orthoplexLiftVec_inr_castAdd, orthoplexLiftVec_inr_natAdd, mul_zero,
          Finset.sum_const_zero, zero_add]
        by_cases hj : j1 = j2
        · subst hj
          have hb : b1 ≠ b2 := fun h => hene (by rw [h1, h2, h])
          rw [Finset.sum_eq_single j1]
          · cases b1 <;> cases b2 <;> simp_all <;> linarith
          · intro c _ hcj; simp [hcj]
          · intro hmem; exact absurd (Finset.mem_univ j1) hmem
        · have hsum : (∑ c : Fin r,
              (if c = j1 then (if b1 then (-1 : ℝ) else 1) else 0) *
              (if c = j2 then (if b2 then (-1 : ℝ) else 1) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun c _ => ?_
            by_cases hc : c = j1
            · subst hc; simp [hj]
            · simp [hc]
          rw [hsum]
          exact ht

/-- Vertex-deletion corollary (`r = 0`): any `N' <= N` inherits the spherical code bound. -/
theorem sphericalCode_subcode {d N N' : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {X : Fin N → Fin d → ℝ} (hX : IsSphericalCode d N t X) (hN' : N' ≤ N) :
    ∃ Y : Fin N' → Fin d → ℝ, IsSphericalCode d N' t Y := by
  simpa using sphericalCode_orthoplex_lift (r := 0) ht hX (by omega)

/-! ## 3. General `m = 3` Regular-Tetrahedron Antiprism Over `Z_4 < O(3)` and Paley `GW(10, 9; Z_4)` -/

/-- Orthogonal 4-cycle representation `Z_4 -> O(3)` generated by `P` acting on the regular tetrahedron. -/
def pMat : Fin 4 → Fin 3 → Fin 3 → ℤ
  | ⟨0, _⟩, r, c => if r = c then 1 else 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, _, _ => 0
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => -1
  | ⟨2, _⟩, _, _ => 0
  | ⟨3, _⟩, ⟨0, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨3, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, _, _ => 0

/-- Unnormalized regular tetrahedron vertices `{(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}`. -/
def tetraVert : Fin 4 → Fin 3 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 1  | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1  | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => -1
  | ⟨2, _⟩, ⟨0, _⟩ => -1 | ⟨2, _⟩, ⟨1, _⟩ => 1  | ⟨2, _⟩, ⟨2, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => -1 | ⟨3, _⟩, ⟨1, _⟩ => -1 | ⟨3, _⟩, ⟨2, _⟩ => 1

private lemma pMat_mul_transpose (e1 e2 : Fin 4) (u v : Fin 3) :
    ∑ c : Fin 3, pMat e1 u c * pMat e2 v c =
      pMat ⟨((e1 : ℕ) + 4 - (e2 : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩ u v := by
  revert e1 e2 u v
  decide

private lemma pMat_zero_eq (u v : Fin 3) :
    pMat 0 u v = if u = v then 1 else 0 := by
  revert u v
  decide

private lemma pMat_sum_zero (u v : Fin 3) :
    ∑ d : Fin 4, pMat d u v = 0 := by
  revert u v
  decide

private lemma tetraVert_norm_sq (a : Fin 4) :
    ∑ c : Fin 3, tetraVert a c * tetraVert a c = 3 := by
  revert a
  decide

private lemma tetraVert_dot_ne (a b : Fin 4) (hab : a ≠ b) :
    ∑ c : Fin 3, tetraVert a c * tetraVert b c = -1 := by
  revert a b hab
  decide

private lemma neg_tetraVert_pMat_le_one (e a b : Fin 4) :
    -(∑ c : Fin 3, ∑ u : Fin 3, tetraVert a c * pMat e u c * tetraVert b u) ≤ 1 := by
  revert e a b
  decide

/-- Boolean test whether two optional `Z_4` exponents are both present with difference `d mod 4`. -/
def matchDiffZ4 (x y : Option (Fin 4)) (d : Fin 4) : Bool :=
  match x, y with
  | some e1, some e2 => ((e1 : ℕ) + 4 - (e2 : ℕ)) % 4 == (d : ℕ)
  | _, _ => false

/-- Difference-count characterization of a generalized weighing matrix `GW(k, s; Z_4)`:
each row has `s` nonzero entries, and for distinct rows `i ≠ j` the pairwise differences
`e_i(m) - e_j(m) mod 4` are uniformly distributed across `Z_4`. -/
def diffCountZ4 {k : ℕ} (M : Fin k → Fin k → Option (Fin 4)) (i j : Fin k) (d : Fin 4) : ℕ :=
  (Finset.univ.filter fun m : Fin k => matchDiffZ4 (M i m) (M j m) d = true).card

def IsGWZ4 (k s : ℕ) (M : Fin k → Fin k → Option (Fin 4)) : Prop :=
  (∀ i : Fin k, (Finset.univ.filter fun m : Fin k => (M i m).isSome).card = s) ∧
  (∀ i j : Fin k, i ≠ j →
    diffCountZ4 M i j 0 = diffCountZ4 M i j 1 ∧
    diffCountZ4 M i j 1 = diffCountZ4 M i j 2 ∧
    diffCountZ4 M i j 2 = diffCountZ4 M i j 3)

instance (k s : ℕ) (M : Fin k → Fin k → Option (Fin 4)) : Decidable (IsGWZ4 k s M) := by
  unfold IsGWZ4 diffCountZ4
  infer_instance

/-- Block entry `W_{l, j, u, c} in {-1, 0, 1}` of the `3k x 3k` real block matrix. -/
def gwBlock {k : ℕ} (M : Fin k → Fin k → Option (Fin 4)) (l j : Fin k) (u c : Fin 3) : ℤ :=
  match M l j with
  | none => 0
  | some e => pMat e u c

/-- Exact real block orthogonality `W * W^T = s * I_(3k)` proved from `IsGWZ4 k s M`. -/
theorem gwBlock_orth {k s : ℕ} {M : Fin k → Fin k → Option (Fin 4)}
    (hM : IsGWZ4 k s M) (l1 l2 : Fin k) (u1 u2 : Fin 3) :
    (∑ j : Fin k, ∑ c : Fin 3, (gwBlock M l1 j u1 c : ℝ) * (gwBlock M l2 j u2 c : ℝ)) =
      if l1 = l2 ∧ u1 = u2 then (s : ℝ) else 0 := by
  suffices hZ : (∑ j : Fin k, ∑ c : Fin 3, gwBlock M l1 j u1 c * gwBlock M l2 j u2 c) =
      if l1 = l2 ∧ u1 = u2 then (s : ℤ) else 0 by
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    push_cast at hR
    simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_natCast, Int.cast_zero] using hR
  by_cases hl : l1 = l2
  · subst hl
    have hterm : ∀ j : Fin k,
        (∑ c : Fin 3, gwBlock M l1 j u1 c * gwBlock M l1 j u2 c) =
          if (M l1 j).isSome then (if u1 = u2 then (1 : ℤ) else 0) else 0 := by
      intro j
      cases hMj : M l1 j with
      | none => simp [gwBlock, hMj]
      | some e =>
        simp only [gwBlock, hMj, Option.isSome_some, ↓reduceIte]
        rw [pMat_mul_transpose e e u1 u2]
        have hmod : ((e : ℕ) + 4 - (e : ℕ)) % 4 = 0 := by omega
        have hfin : (⟨((e : ℕ) + 4 - (e : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) = 0 :=
          Fin.ext hmod
        rw [hfin, pMat_zero_eq]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hM.1 l1]
    simp only [true_and]
    split_ifs <;> simp
  · simp only [hl, false_and, ↓reduceIte]
    have hterm : ∀ j : Fin k,
        (∑ c : Fin 3, gwBlock M l1 j u1 c * gwBlock M l2 j u2 c) =
          ∑ d : Fin 4,
            if matchDiffZ4 (M l1 j) (M l2 j) d = true then pMat d u1 u2 else 0 := by
      intro j
      cases h1 : M l1 j with
      | none => simp [gwBlock, matchDiffZ4, h1]
      | some e1 =>
        cases h2 : M l2 j with
        | none => simp [gwBlock, matchDiffZ4, h2]
        | some e2 =>
          simp only [gwBlock, matchDiffZ4, h1, h2, beq_iff_eq]
          rw [pMat_mul_transpose e1 e2 u1 u2]
          set d0 : Fin 4 := ⟨((e1 : ℕ) + 4 - (e2 : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩
          symm
          rw [Finset.sum_eq_single d0]
          · simp [d0]
          · intro d _ hd
            have hne : ((e1 : ℕ) + 4 - (e2 : ℕ)) % 4 ≠ (d : ℕ) :=
              fun h => hd (Fin.ext h).symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ d0) hmem
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ d : Fin 4,
        (∑ j : Fin k, if matchDiffZ4 (M l1 j) (M l2 j) d = true then pMat d u1 u2 else 0) =
          (diffCountZ4 M l1 l2 d : ℤ) * pMat d u1 u2 := by
      intro d
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    simp_rw [hinner]
    obtain ⟨h01, h12, h23⟩ := hM.2 l1 l2 hl
    have hconst : ∀ d : Fin 4, diffCountZ4 M l1 l2 d = diffCountZ4 M l1 l2 0 := by
      intro d
      fin_cases d
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
    simp_rw [hconst, ← Finset.mul_sum, pMat_sum_zero, mul_zero]

/-- Index set of the `8k` vertices of the `m = 3` regular-tetrahedron antiprism on `S^(3k)`. -/
abbrev TetraAntiprismIdx (k : ℕ) := Bool × Fin k × Fin 4

lemma card_tetraAntiprismIdx (k : ℕ) : Fintype.card (TetraAntiprismIdx k) = 8 * k := by
  simp [TetraAntiprismIdx]
  ring

/-- The `8k` vertices of the `m = 3` regular-tetrahedron antiprism in `R^(3k+1)`. -/
noncomputable def tetraAntiprismVec {k : ℕ} (M : Fin k → Fin k → Option (Fin 4)) (s : ℕ) :
    TetraAntiprismIdx k → (Fin (3 * k + 1) → ℝ)
  | (false, j, a) => fun coord =>
    if h : (coord : ℕ) < 3 * k then
      if (coord : ℕ) / 3 = (j : ℕ) then
        Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a ⟨(coord : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : ℝ)
      else 0
    else
      Real.sqrt (tStarSimplex 3 s)
  | (true, l, b) => fun coord =>
    if h : (coord : ℕ) < 3 * k then
      -(Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
        ∑ u : Fin 3,
          (gwBlock M l ⟨(coord : ℕ) / 3, by omega⟩ u ⟨(coord : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : ℝ) *
          (tetraVert b u : ℝ)
    else
      -Real.sqrt (tStarSimplex 3 s)

/-- Split a sum over `Fin (3 * k + 1)` into `(j : Fin k, c : Fin 3)` plus the last coordinate. -/
private lemma sum_fin_three_mul_add_one {k : ℕ} (f : Fin (3 * k + 1) → ℝ) :
    (∑ i : Fin (3 * k + 1), f i) =
      (∑ j : Fin k, ∑ c : Fin 3, f ⟨3 * (j : ℕ) + (c : ℕ), by omega⟩) + f (Fin.last (3 * k)) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
    { toFun := fun p => ⟨3 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
      invFun := fun i => (⟨(i : ℕ) / 3, by omega⟩, ⟨(i : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨j, c⟩ => by
        ext
        · dsimp only; omega
        · dsimp only; omega
      right_inv := fun i => by
        ext
        dsimp only
        omega }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ (fun p => rfl)).symm

private lemma tetra_r_sq {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt ((1 - tStarSimplex 3 s) / 3) * Real.sqrt ((1 - tStarSimplex 3 s) / 3) =
      (1 - tStarSimplex 3 s) / 3 := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : 0 ≤ (1 - tStarSimplex 3 (s : ℝ)) / 3 := by
    linarith [tStarSimplex_lt_one (m := 3) (s := s) (by norm_num) hsR]
  exact Real.mul_self_sqrt h1

private lemma tetra_lower_scale_sq {s : ℕ} (hs : 1 ≤ s) :
    let r := Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s
    r * r * (s : ℝ) = (1 - tStarSimplex 3 s) / 3 := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  dsimp only
  have hr2 := tetra_r_sq hs
  calc
    (Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
        (Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) * (s : ℝ)
        = (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * Real.sqrt ((1 - tStarSimplex 3 s) / 3)) *
          ((s : ℝ) / (Real.sqrt s * Real.sqrt s)) := by ring
    _ = ((1 - tStarSimplex 3 s) / 3) * ((s : ℝ) / (s : ℝ)) := by
          rw [hr2, Real.mul_self_sqrt hs_pos.le]
    _ = (1 - tStarSimplex 3 s) / 3 := by
          rw [div_self hs_pos.ne', mul_one]

private lemma tetra_upper_coord {k s : ℕ} (M : Fin k → Fin k → Option (Fin 4))
    (j m : Fin k) (a : Fin 4) (c : Fin 3) :
    tetraAntiprismVec M s (false, j, a) ⟨3 * (m : ℕ) + (c : ℕ), by omega⟩ =
      if m = j then Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ) else 0 := by
  have hlt : 3 * (m : ℕ) + (c : ℕ) < 3 * k := by omega
  have hdiv : (3 * (m : ℕ) + (c : ℕ)) / 3 = (m : ℕ) := by omega
  have hmod : (3 * (m : ℕ) + (c : ℕ)) % 3 = (c : ℕ) := by omega
  simp only [tetraAntiprismVec, hlt, ↓reduceDIte, hdiv, Fin.ext_iff]
  have hfin : (⟨(3 * (m : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c :=
    Fin.ext hmod
  rw [hfin]

private lemma tetra_lower_coord {k s : ℕ} (M : Fin k → Fin k → Option (Fin 4))
    (l m : Fin k) (b : Fin 4) (c : Fin 3) :
    tetraAntiprismVec M s (true, l, b) ⟨3 * (m : ℕ) + (c : ℕ), by omega⟩ =
      -(Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
        ∑ u : Fin 3, (gwBlock M l m u c : ℝ) * (tetraVert b u : ℝ) := by
  have hlt : 3 * (m : ℕ) + (c : ℕ) < 3 * k := by omega
  have hdiv : (⟨(3 * (m : ℕ) + (c : ℕ)) / 3, by omega⟩ : Fin k) = m := by
    apply Fin.ext; dsimp only; omega
  have hmod : (⟨(3 * (m : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = c := by
    apply Fin.ext; dsimp only; omega
  simp only [tetraAntiprismVec, hlt, ↓reduceDIte, hdiv, hmod]

private lemma tetra_upper_last {k s : ℕ} (M : Fin k → Fin k → Option (Fin 4))
    (j : Fin k) (a : Fin 4) :
    tetraAntiprismVec M s (false, j, a) (Fin.last (3 * k)) = Real.sqrt (tStarSimplex 3 s) := by
  simp [tetraAntiprismVec]

private lemma tetra_lower_last {k s : ℕ} (M : Fin k → Fin k → Option (Fin 4))
    (l : Fin k) (b : Fin 4) :
    tetraAntiprismVec M s (true, l, b) (Fin.last (3 * k)) = -Real.sqrt (tStarSimplex 3 s) := by
  simp [tetraAntiprismVec]

private lemma tetra_lower_dot {k s : ℕ} {M : Fin k → Fin k → Option (Fin 4)}
    (hs : 1 ≤ s) (hM : IsGWZ4 k s M) (l1 l2 : Fin k) (b1 b2 : Fin 4) :
    eucDot (tetraAntiprismVec M s (true, l1, b1)) (tetraAntiprismVec M s (true, l2, b2)) =
      (if l1 = l2 then ((1 - tStarSimplex 3 s) / 3) *
        (∑ u : Fin 3, (tetraVert b1 u : ℝ) * (tetraVert b2 u : ℝ)) else 0) +
      tStarSimplex 3 s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht0 : 0 ≤ tStarSimplex 3 (s : ℝ) := (tStarSimplex_pos (by norm_num) hsR).le
  set r : ℝ := Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s
  unfold eucDot
  rw [sum_fin_three_mul_add_one]
  simp only [tetra_lower_coord, tetra_lower_last, neg_mul_neg, Real.mul_self_sqrt ht0]
  congr 1
  have hneg : ∀ m : Fin k, ∀ c : Fin 3,
      (-(Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
        ∑ u1 : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (tetraVert b1 u1 : ℝ)) *
      (-(Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
        ∑ u2 : Fin 3, (gwBlock M l2 m u2 c : ℝ) * (tetraVert b2 u2 : ℝ)) =
      (r * ∑ u1 : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (tetraVert b1 u1 : ℝ)) *
      (r * ∑ u2 : Fin 3, (gwBlock M l2 m u2 c : ℝ) * (tetraVert b2 u2 : ℝ)) := by
    intro m c; dsimp only [r]; ring
  simp_rw [hneg]
  have hfactor :
      (∑ m : Fin k, ∑ c : Fin 3,
        (r * ∑ u1 : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (tetraVert b1 u1 : ℝ)) *
        (r * ∑ u2 : Fin 3, (gwBlock M l2 m u2 c : ℝ) * (tetraVert b2 u2 : ℝ))) =
      r * r * ∑ u1 : Fin 3, ∑ u2 : Fin 3,
        (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
        (∑ m : Fin k, ∑ c : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := by
    have h1 : ∀ m : Fin k, ∀ c : Fin 3,
        (r * ∑ u1 : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (tetraVert b1 u1 : ℝ)) *
        (r * ∑ u2 : Fin 3, (gwBlock M l2 m u2 c : ℝ) * (tetraVert b2 u2 : ℝ)) =
        r * r * ∑ u1 : Fin 3, ∑ u2 : Fin 3,
          (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
          ((gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := by
      intro m c
      rw [show (r * ∑ u1 : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (tetraVert b1 u1 : ℝ)) *
          (r * ∑ u2 : Fin 3, (gwBlock M l2 m u2 c : ℝ) * (tetraVert b2 u2 : ℝ)) =
          r * r * ((∑ u1 : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (tetraVert b1 u1 : ℝ)) *
            (∑ u2 : Fin 3, (gwBlock M l2 m u2 c : ℝ) * (tetraVert b2 u2 : ℝ))) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u2 _ => ?_
      ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    calc
      (∑ m : Fin k, ∑ c : Fin 3, ∑ u1 : Fin 3, ∑ u2 : Fin 3,
          (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
          ((gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)))
          = ∑ m : Fin k, ∑ u1 : Fin 3, ∑ c : Fin 3, ∑ u2 : Fin 3,
              (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
              ((gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ u1 : Fin 3, ∑ m : Fin k, ∑ c : Fin 3, ∑ u2 : Fin 3,
            (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
            ((gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := Finset.sum_comm
      _ = ∑ u1 : Fin 3, ∑ m : Fin k, ∑ u2 : Fin 3, ∑ c : Fin 3,
            (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
            ((gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := by
          refine Finset.sum_congr rfl fun u1 _ =>
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ u1 : Fin 3, ∑ u2 : Fin 3, ∑ m : Fin k, ∑ c : Fin 3,
            (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
            ((gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := by
          refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
      _ = ∑ u1 : Fin 3, ∑ u2 : Fin 3,
            (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) *
            (∑ m : Fin k, ∑ c : Fin 3, (gwBlock M l1 m u1 c : ℝ) * (gwBlock M l2 m u2 c : ℝ)) := by
          refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun u2 _ => ?_
          simp_rw [← Finset.mul_sum]
  rw [hfactor]
  simp_rw [gwBlock_orth hM l1 l2]
  by_cases hl : l1 = l2
  · subst hl
    simp only [true_and, ↓reduceIte]
    have hdiag : (∑ u1 : Fin 3, ∑ u2 : Fin 3,
        (tetraVert b1 u1 : ℝ) * (tetraVert b2 u2 : ℝ) * (if u1 = u2 then (s : ℝ) else 0)) =
        (s : ℝ) * ∑ u : Fin 3, (tetraVert b1 u : ℝ) * (tetraVert b2 u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [Finset.sum_eq_single u1]
      · simp [mul_comm]
      · intro u2 _ hne; simp [hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ u1) hmem
    rw [hdiag, ← mul_assoc, tetra_lower_scale_sq hs]
  · simp [hl]

/-- Every vertex of the `m = 3` regular-tetrahedron antiprism has exact unit norm on `S^(3k)`. -/
theorem tetraAntiprismVec_unit_norm {k s : ℕ} {M : Fin k → Fin k → Option (Fin 4)}
    (hs : 1 ≤ s) (hM : IsGWZ4 k s M) (x : TetraAntiprismIdx k) :
    eucDot (tetraAntiprismVec M s x) (tetraAntiprismVec M s x) = 1 := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht0 : 0 ≤ tStarSimplex 3 (s : ℝ) := (tStarSimplex_pos (by norm_num) hsR).le
  rcases x with ⟨layer, idx, a⟩
  have hnorm3 : (∑ c : Fin 3, (tetraVert a c : ℝ) * (tetraVert a c : ℝ)) = 3 := by
    have hZ := congrArg (Int.cast (R := ℝ)) (tetraVert_norm_sq a)
    push_cast at hZ
    exact hZ
  cases layer
  · unfold eucDot
    rw [sum_fin_three_mul_add_one]
    simp only [tetra_upper_coord, tetra_upper_last, Real.mul_self_sqrt ht0]
    rw [Finset.sum_eq_single idx]
    · simp only [↓reduceIte]
      have hfac :
          (∑ c : Fin 3,
            (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ)) *
            (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ))) =
          ((1 - tStarSimplex 3 s) / 3) *
            ∑ c : Fin 3, (tetraVert a c : ℝ) * (tetraVert a c : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hr2 := tetra_r_sq hs
        calc
          (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ)) *
              (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ))
              = (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * Real.sqrt ((1 - tStarSimplex 3 s) / 3)) *
                ((tetraVert a c : ℝ) * (tetraVert a c : ℝ)) := by ring
          _ = ((1 - tStarSimplex 3 s) / 3) * ((tetraVert a c : ℝ) * (tetraVert a c : ℝ)) := by
                rw [hr2]
      rw [hfac, hnorm3]
      ring
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd (Finset.mem_univ idx) hmem
  · rw [tetra_lower_dot hs hM idx idx a a]
    simp only [↓reduceIte, hnorm3]
    ring

/-- Every pair of distinct vertices in the `m = 3` regular-tetrahedron antiprism has
inner product `<= t*(3, s) = 1 / (6*sqrt(s) + 1)`. -/
theorem tetraAntiprismVec_inner_le {k s : ℕ} {M : Fin k → Fin k → Option (Fin 4)}
    (hs : 1 ≤ s) (hM : IsGWZ4 k s M) {x y : TetraAntiprismIdx k} (hxy : x ≠ y) :
    eucDot (tetraAntiprismVec M s x) (tetraAntiprismVec M s y) ≤ tStarSimplex 3 s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht0 : 0 ≤ tStarSimplex 3 (s : ℝ) := (tStarSimplex_pos (by norm_num) hsR).le
  have ht1 : 0 ≤ 1 - tStarSimplex 3 (s : ℝ) := by
    linarith [tStarSimplex_lt_one (m := 3) (s := s) (by norm_num) hsR]
  have hcross : ∀ (j l : Fin k) (a b : Fin 4),
      eucDot (tetraAntiprismVec M s (false, j, a)) (tetraAntiprismVec M s (true, l, b)) ≤
        tStarSimplex 3 s := by
    intro j l a b
    unfold eucDot
    rw [sum_fin_three_mul_add_one]
    simp only [tetra_upper_coord, tetra_lower_coord, tetra_upper_last, tetra_lower_last,
      mul_neg, Real.mul_self_sqrt ht0]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hfac :
          (∑ c : Fin 3,
            (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ)) *
            (-(Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
              ∑ u : Fin 3, (gwBlock M l j u c : ℝ) * (tetraVert b u : ℝ))) =
          ((1 - tStarSimplex 3 s) / (3 * Real.sqrt s)) *
            (-(∑ c : Fin 3, ∑ u : Fin 3,
              (tetraVert a c : ℝ) * (gwBlock M l j u c : ℝ) * (tetraVert b u : ℝ))) := by
        have hr2 := tetra_r_sq hs
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        calc
          (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert a c : ℝ)) *
              (-(Real.sqrt ((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
                ((gwBlock M l j u c : ℝ) * (tetraVert b u : ℝ)))
              = -(((Real.sqrt ((1 - tStarSimplex 3 s) / 3) * Real.sqrt ((1 - tStarSimplex 3 s) / 3)) /
                  Real.sqrt s) *
                ((tetraVert a c : ℝ) * (gwBlock M l j u c : ℝ) * (tetraVert b u : ℝ))) := by ring
          _ = -((((1 - tStarSimplex 3 s) / 3) / Real.sqrt s) *
                ((tetraVert a c : ℝ) * (gwBlock M l j u c : ℝ) * (tetraVert b u : ℝ))) := by rw [hr2]
          _ = -(((1 - tStarSimplex 3 s) / (3 * Real.sqrt s)) *
                ((tetraVert a c : ℝ) * (gwBlock M l j u c : ℝ) * (tetraVert b u : ℝ))) := by ring
      rw [hfac]
      have hcoeff : 0 ≤ (1 - tStarSimplex 3 (s : ℝ)) / (3 * Real.sqrt (s : ℝ)) :=
        div_nonneg ht1 (by positivity)
      cases hMlj : M l j with
      | none =>
        simp only [gwBlock, hMlj, Int.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero,
          neg_zero]
        linarith
      | some e =>
        simp only [gwBlock, hMlj]
        have hle1 : -(∑ c : Fin 3, ∑ u : Fin 3,
            (tetraVert a c : ℝ) * (pMat e u c : ℝ) * (tetraVert b u : ℝ)) ≤ 1 := by
          have hZ : (-(∑ c : Fin 3, ∑ u : Fin 3,
              tetraVert a c * pMat e u c * tetraVert b u) : ℤ) ≤ 1 :=
            neg_tetraVert_pMat_le_one e a b
          exact_mod_cast hZ
        have hbal := tStarSimplex_balance (m := 3) (s := s) (by norm_num) hsR
        have hmul : ((1 - tStarSimplex 3 (s : ℝ)) / (3 * Real.sqrt (s : ℝ))) *
            (-(∑ c : Fin 3, ∑ u : Fin 3,
              (tetraVert a c : ℝ) * (pMat e u c : ℝ) * (tetraVert b u : ℝ))) ≤
            ((1 - tStarSimplex 3 (s : ℝ)) / (3 * Real.sqrt (s : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hle1 hcoeff
        linarith
    · intro m _ hm; simp [hm]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rcases x with ⟨lx, ix, ax⟩
  rcases y with ⟨ly, iy, ay⟩
  cases lx <;> cases ly
  · -- Upper vs Upper
    unfold eucDot
    rw [sum_fin_three_mul_add_one]
    simp only [tetra_upper_coord, tetra_upper_last, Real.mul_self_sqrt ht0]
    by_cases hij : ix = iy
    · subst hij
      have hab : ax ≠ ay := fun h => hxy (by rw [h])
      rw [Finset.sum_eq_single ix]
      · simp only [↓reduceIte]
        have hdot : (∑ c : Fin 3, (tetraVert ax c : ℝ) * (tetraVert ay c : ℝ)) = -1 := by
          have hZ := congrArg (Int.cast (R := ℝ)) (tetraVert_dot_ne ax ay hab)
          push_cast at hZ
          exact hZ
        have hfac :
            (∑ c : Fin 3,
              (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert ax c : ℝ)) *
              (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert ay c : ℝ))) =
            ((1 - tStarSimplex 3 s) / 3) *
              ∑ c : Fin 3, (tetraVert ax c : ℝ) * (tetraVert ay c : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hr2 := tetra_r_sq hs
          calc
            (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert ax c : ℝ)) *
                (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert ay c : ℝ))
                = (Real.sqrt ((1 - tStarSimplex 3 s) / 3) * Real.sqrt ((1 - tStarSimplex 3 s) / 3)) *
                  ((tetraVert ax c : ℝ) * (tetraVert ay c : ℝ)) := by ring
            _ = ((1 - tStarSimplex 3 s) / 3) * ((tetraVert ax c : ℝ) * (tetraVert ay c : ℝ)) := by
                  rw [hr2]
        rw [hfac, hdot]
        linarith
      · intro m _ hm; simp [hm]
      · intro hmem; exact absurd (Finset.mem_univ ix) hmem
    · have hzero : (∑ m : Fin k, ∑ c : Fin 3,
          (if m = ix then Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert ax c : ℝ) else 0) *
          (if m = iy then Real.sqrt ((1 - tStarSimplex 3 s) / 3) * (tetraVert ay c : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m = ix
        · subst hm; simp [hij]
        · simp [hm]
      rw [hzero, zero_add]
  · exact hcross ix iy ax ay
  · rw [eucDot_symm]
    exact hcross iy ix ay ax
  · -- Lower vs Lower
    rw [tetra_lower_dot hs hM ix iy ax ay]
    by_cases hij : ix = iy
    · subst hij
      have hab : ax ≠ ay := fun h => hxy (by rw [h])
      simp only [↓reduceIte]
      have hdot : (∑ c : Fin 3, (tetraVert ax c : ℝ) * (tetraVert ay c : ℝ)) = -1 := by
        have hZ := congrArg (Int.cast (R := ℝ)) (tetraVert_dot_ne ax ay hab)
        push_cast at hZ
        exact hZ
      rw [hdot]
      linarith
    · simp [hij]

/-- Existence of the `8k`-point regular-tetrahedron antiprism spherical code on `S^(3k)`. -/
theorem tetraAntiprism_code {k s : ℕ} {M : Fin k → Fin k → Option (Fin 4)}
    (hs : 1 ≤ s) (hM : IsGWZ4 k s M) :
    ∃ X : Fin (8 * k) → Fin (3 * k + 1) → ℝ,
      IsSphericalCode (3 * k + 1) (8 * k) (tStarSimplex 3 s) X := by
  have hcard : Fintype.card (Fin (8 * k)) ≤ Fintype.card (TetraAntiprismIdx k) := by
    rw [Fintype.card_fin, card_tetraAntiprismIdx]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun i => tetraAntiprismVec M s (e i),
    fun i => tetraAntiprismVec_unit_norm hs hM (e i),
    fun i j hij => tetraAntiprismVec_inner_le hs hM (fun h => hij (e.injective h))⟩

/-! ### Explicit Paley `GW(10, 9; Z_4)` Over `F_9 = F_3[x]/(x^2 + 1)` -/

/-- Quartic multiplicative character `chi : F_9* -> Z_4` with generator `g = 1 + x`
(`chi(g^r) = r mod 4`, indexed by `3*a + b in Fin 9` representing `a + b*x`). -/
private def chi9 : Fin 9 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2  -- x = g^6
  | ⟨2, _⟩ => 2  -- 2x = g^2
  | ⟨3, _⟩ => 0  -- 1 = g^0
  | ⟨4, _⟩ => 1  -- 1 + x = g^1
  | ⟨5, _⟩ => 3  -- 1 + 2x = g^3
  | ⟨6, _⟩ => 0  -- 2 = g^4
  | ⟨7, _⟩ => 3  -- 2 + x = g^7
  | ⟨8, _⟩ => 1  -- 2 + 2x = g^5

/-- Explicit `10 x 10` Paley generalized weighing matrix `GW(10, 9; Z_4)` over `F_9`. -/
def paleyGW10 (i j : Fin 10) : Option (Fin 4) :=
  if i = j then none
  else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then some 0
  else
    let ai := ((i : ℕ) - 1) / 3
    let bi := ((i : ℕ) - 1) % 3
    let aj := ((j : ℕ) - 1) / 3
    let bj := ((j : ℕ) - 1) % 3
    let da := (ai + 3 - aj) % 3
    let db := (bi + 3 - bj) % 3
    some (chi9 ⟨3 * da + db, by omega⟩)

/-- Exact kernel verification of `GW(10, 9; Z_4)` over `F_9`. -/
theorem paleyGW10_isGWZ4 : IsGWZ4 10 9 paleyGW10 := by
  decide

/-- Certified `80`-point rational-Gram spherical code on `S^30` (`d = 31`) with exact `t* = 1/19`. -/
theorem paleyGW10_s30_code :
    ∃ X : Fin 80 → Fin 31 → ℝ, IsSphericalCode 31 80 (1 / 19 : ℝ) X := by
  obtain ⟨X, hX⟩ := tetraAntiprism_code (by norm_num) paleyGW10_isGWZ4
  rw [Nat.cast_ofNat, tStarSimplex_3_9] at hX
  exact ⟨X, hX⟩

/-! ## 4. Complex Butson-3 / Paley-3 Triangle Antiprisms in `R^(2k+1)` -/

/-- An element `a + b * omega` of the Eisenstein integer ring `Z[omega]`. -/
structure ZOmega where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩
def omega2 : ZOmega := ⟨-1, -1⟩
def ofNat (n : ℕ) : ZOmega := ⟨(n : ℤ), 0⟩

def ofExp : Fin 3 → ZOmega
  | ⟨0, _⟩ => one
  | ⟨1, _⟩ => omega
  | ⟨2, _⟩ => omega2

def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩

def mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩

end ZOmega

noncomputable def omegaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omegaC_sq : omegaC ^ 2 = -1 - omegaC := by
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, omegaC]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [pow_two, Complex.mul_im, omegaC]
    ring

private lemma star_omegaC : star omegaC = -1 - omegaC := by
  apply Complex.ext
  · simp [omegaC]; ring
  · simp [omegaC]

private lemma omegaC_mul_star : omegaC * star omegaC = 1 := by
  rw [star_omegaC]
  apply Complex.ext
  · simp [Complex.mul_re, omegaC]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [Complex.mul_im, omegaC]; ring

private lemma omegaC_cube : omegaC ^ 3 = 1 := by
  calc
    omegaC ^ 3 = omegaC ^ 2 * omegaC := by ring
    _ = (-1 - omegaC) * omegaC := by rw [omegaC_sq]
    _ = -omegaC - omegaC ^ 2 := by ring
    _ = -omegaC - (-1 - omegaC) := by rw [omegaC_sq]
    _ = 1 := by ring

private lemma omegaC_pow_mul_star (a : ℕ) : omegaC ^ a * star (omegaC ^ a) = 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, star_mul]
    calc
      omegaC ^ n * omegaC * (star omegaC * star (omegaC ^ n))
          = (omegaC ^ n * star (omegaC ^ n)) * (omegaC * star omegaC) := by ring
      _ = 1 * 1 := by rw [ih, omegaC_mul_star]
      _ = 1 := by ring

private lemma omegaC_pow_re_eq (a b : Fin 3) (hab : a ≠ b) :
    (omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ))).re = -(1 / 2 : ℝ) := by
  have hsq : omegaC * omegaC = -1 - omegaC := by rw [← pow_two, omegaC_sq]
  have hstar2 : (-1 - omegaC) * (-1 - omegaC) = omegaC := by linear_combination omegaC_sq
  have h12 : omegaC * ((-1 - omegaC) * (-1 - omegaC)) = -1 - omegaC := by rw [hstar2, hsq]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp [omegaC]
  · simp only [pow_zero, one_mul, pow_two, star_mul, star_omegaC]; rw [hstar2]; rfl
  · simp [omegaC]
  · exact absurd rfl hab
  · simp only [pow_one, pow_two, star_mul, star_omegaC]; rw [h12]; simp [omegaC]; norm_num
  · simp only [pow_zero, star_one, mul_one, pow_two]; rw [hsq]; simp [omegaC]; norm_num
  · simp only [pow_one, pow_two, star_omegaC]; rw [hsq, hstar2]; rfl
  · exact absurd rfl hab

private lemma neg_omegaC_triple_re_le (a b c : Fin 3) :
    -(omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * omegaC ^ (c : ℕ))).re ≤ (1 / 2 : ℝ) := by
  have hsq : omegaC * omegaC = -1 - omegaC := by rw [← pow_two, omegaC_sq]
  have hre : ∀ r : Fin 3, -(omegaC ^ (r : ℕ)).re ≤ (1 / 2 : ℝ) := by
    intro r
    fin_cases r
    · norm_num
    · simp [omegaC]
    · simp only [pow_two]; rw [hsq]; simp [omegaC]; norm_num
  have hstar : ∀ d : Fin 3, star (omegaC ^ (d : ℕ)) = omegaC ^ ((3 - (d : ℕ)) % 3) := by
    intro d
    fin_cases d
    · simp
    · simp only [pow_one, Nat.reduceSub, Nat.reduceMod, pow_two]; rw [star_omegaC, hsq]
    · simp only [Nat.reduceSub, Nat.one_mod, pow_one, pow_two, star_mul, star_omegaC]
      linear_combination omegaC_sq
  rw [star_mul, hstar b, hstar c]
  have hpow : omegaC ^ (a : ℕ) * (omegaC ^ ((3 - (c : ℕ)) % 3) * omegaC ^ ((3 - (b : ℕ)) % 3)) =
      omegaC ^ (((a : ℕ) + (3 - (c : ℕ)) % 3 + (3 - (b : ℕ)) % 3) % 3) := by
    rw [← pow_add, ← pow_add, add_assoc]
    set n := (a : ℕ) + ((3 - (c : ℕ)) % 3 + (3 - (b : ℕ)) % 3)
    have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, omegaC_cube, one_pow, one_mul]
  rw [hpow]
  exact hre ⟨((a : ℕ) + (3 - (c : ℕ)) % 3 + (3 - (b : ℕ)) % 3) % 3, Nat.mod_lt _ (by norm_num)⟩

noncomputable def ZOmega.toComplex (z : ZOmega) : ℂ :=
  (z.a : ℂ) + (z.b : ℂ) * omegaC

private lemma ZOmega.toComplex_zero : ZOmega.zero.toComplex = 0 := by
  simp [ZOmega.toComplex, ZOmega.zero]

private lemma ZOmega.toComplex_ofNat (n : ℕ) : (ZOmega.ofNat n).toComplex = (n : ℂ) := by
  simp [ZOmega.toComplex, ZOmega.ofNat]

private lemma ZOmega.toComplex_add (x y : ZOmega) :
    (x.add y).toComplex = x.toComplex + y.toComplex := by
  simp [ZOmega.toComplex, ZOmega.add]; ring

private lemma ZOmega.toComplex_mul (x y : ZOmega) :
    (x.mul y).toComplex = x.toComplex * y.toComplex := by
  simp only [ZOmega.toComplex, ZOmega.mul, Int.cast_sub, Int.cast_mul, Int.cast_add]
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * omegaC_sq

private lemma ZOmega.toComplex_conj (x : ZOmega) :
    x.conj.toComplex = star x.toComplex := by
  simp only [ZOmega.toComplex, ZOmega.conj, Int.cast_sub, Int.cast_neg,
    Complex.star_def, map_add, map_mul, map_intCast]
  have hs : (starRingEnd ℂ) omegaC = -1 - omegaC := star_omegaC
  rw [hs]; ring

private lemma ZOmega.toComplex_ofExp (c : Fin 3) :
    (ZOmega.ofExp c).toComplex = omegaC ^ (c : ℕ) := by
  fin_cases c
  · simp [ZOmega.ofExp, ZOmega.one, ZOmega.toComplex]
  · simp [ZOmega.ofExp, ZOmega.omega, ZOmega.toComplex]
  · simp only [ZOmega.ofExp, ZOmega.omega2, ZOmega.toComplex, Int.cast_neg, Int.cast_one]
    rw [omegaC_sq]; ring

def sumFin : {n : ℕ} → (Fin n → ZOmega) → ZOmega
  | 0, _ => ZOmega.zero
  | n + 1, f => (sumFin (fun i : Fin n => f i.castSucc)).add (f (Fin.last n))

private lemma toComplex_sumFin : ∀ {n : ℕ} (f : Fin n → ZOmega),
    (sumFin f).toComplex = ∑ i : Fin n, (f i).toComplex
  | 0, _ => by simp [sumFin, ZOmega.toComplex_zero]
  | n + 1, f => by
    rw [sumFin, ZOmega.toComplex_add, toComplex_sumFin, Fin.sum_univ_castSucc]

/-- A `k x k` complex Butson-3 weighing matrix of weight `s` over `{0, 1, omega, omega^2}`. -/
def IsButson3Weighing (k s : ℕ) (W : Fin k → Fin k → ZOmega) : Prop :=
  (∀ i j, W i j = ZOmega.zero ∨ ∃ c : Fin 3, W i j = ZOmega.ofExp c) ∧
  (∀ i j, sumFin (fun m => (W i m).mul (W j m).conj) =
    if i = j then ZOmega.ofNat s else ZOmega.zero)

instance (k s : ℕ) (W : Fin k → Fin k → ZOmega) : Decidable (IsButson3Weighing k s W) := by
  unfold IsButson3Weighing
  infer_instance

abbrev TriAntiprismIdx (k : ℕ) := Bool × Fin k × Fin 3

private lemma card_triAntiprismIdx (k : ℕ) : Fintype.card (TriAntiprismIdx k) = 6 * k := by
  simp [TriAntiprismIdx]; ring

noncomputable def realDotC {k : ℕ} (u v : (Fin k → ℂ) × ℝ) : ℝ :=
  (∑ j : Fin k, (u.1 j * star (v.1 j)).re) + u.2 * v.2

/-- Isometric embedding of `C^k x R` into `R^(2k+1)`. -/
def complexPairToReal {k : ℕ} (v : (Fin k → ℂ) × ℝ) : Fin (2 * k + 1) → ℝ := fun i =>
  if h : (i : ℕ) < 2 * k then
    if (i : ℕ) % 2 = 0 then (v.1 ⟨(i : ℕ) / 2, by omega⟩).re
    else (v.1 ⟨(i : ℕ) / 2, by omega⟩).im
  else v.2

private lemma eucDot_complexPairToReal {k : ℕ} (u v : (Fin k → ℂ) × ℝ) :
    eucDot (complexPairToReal u) (complexPairToReal v) = realDotC u v := by
  unfold eucDot realDotC
  rw [Fin.sum_univ_castSucc]
  have hlast : complexPairToReal u (Fin.last (2 * k)) * complexPairToReal v (Fin.last (2 * k)) =
      u.2 * v.2 := by
    simp [complexPairToReal]
  rw [hlast]
  congr 1
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p => ⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
      invFun := fun i => (⟨(i : ℕ) / 2, by omega⟩, ⟨(i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨j, b⟩ => by ext <;> dsimp only <;> omega
      right_inv := fun i => by ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e (fun p =>
    complexPairToReal u (e p).castSucc * complexPairToReal v (e p).castSucc)
    (fun i => complexPairToReal u i.castSucc * complexPairToReal v i.castSucc) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  have h0lt : 2 * (j : ℕ) + 0 < 2 * k := by omega
  have h1lt : 2 * (j : ℕ) + 1 < 2 * k := by omega
  have h0div : (⟨(2 * (j : ℕ) + 0) / 2, by omega⟩ : Fin k) = j := by
    apply Fin.ext; dsimp only; omega
  have h1div : (⟨(2 * (j : ℕ) + 1) / 2, by omega⟩ : Fin k) = j := by
    apply Fin.ext; dsimp only; omega
  have h0mod : (2 * (j : ℕ) + 0) % 2 = 0 := by omega
  have h1mod : (2 * (j : ℕ) + 1) % 2 ≠ 0 := by omega
  simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
    complexPairToReal, h0lt, h1lt, ↓reduceDIte, h0mod, h1mod, ↓reduceIte, h0div, h1div,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma realDotC_symm {k : ℕ} (u v : (Fin k → ℂ) × ℝ) : realDotC u v = realDotC v u := by
  rw [← eucDot_complexPairToReal, ← eucDot_complexPairToReal, eucDot_symm]

noncomputable def triAntiprismVec {k : ℕ} (W : Fin k → Fin k → ZOmega) (s : ℕ) :
    TriAntiprismIdx k → (Fin k → ℂ) × ℝ
  | (false, j, a) =>
    (fun m => if m = j then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) else 0,
     Real.sqrt (tStarSimplex 2 s))
  | (true, l, b) =>
    (fun m => -((Real.sqrt (1 - tStarSimplex 2 s) / Real.sqrt s : ℝ) : ℂ) *
      omegaC ^ (b : ℕ) * (W l m).toComplex,
     -Real.sqrt (tStarSimplex 2 s))

private lemma gram_complex {k s : ℕ} {W : Fin k → Fin k → ZOmega}
    (hW : IsButson3Weighing k s W) (i j : Fin k) :
    ∑ m : Fin k, (W i m).toComplex * star (W j m).toComplex =
      if i = j then (s : ℂ) else 0 := by
  have h := congrArg ZOmega.toComplex (hW.2 i j)
  rw [toComplex_sumFin] at h
  have hcongr : (∑ m : Fin k, ((W i m).mul (W j m).conj).toComplex) =
      ∑ m : Fin k, (W i m).toComplex * star (W j m).toComplex := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ZOmega.toComplex_mul, ZOmega.toComplex_conj]
  rw [hcongr] at h
  rw [h]
  split_ifs
  · exact ZOmega.toComplex_ofNat s
  · exact ZOmega.toComplex_zero

private lemma tri_r2_eq {s : ℕ} (hs : 1 ≤ s) :
    let r : ℝ := Real.sqrt (1 - tStarSimplex 2 s) / Real.sqrt s
    r * r * (s : ℝ) = 1 - tStarSimplex 2 s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht1 : 0 ≤ 1 - tStarSimplex 2 (s : ℝ) := by
    linarith [tStarSimplex_lt_one (m := 2) (s := s) (by norm_num) hsR]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  dsimp only
  field_simp [hne]
  rw [Real.sq_sqrt ht1, Real.sq_sqrt hs_pos.le]

/-- General `m = 2` triangle antiprism spherical code on `S^(2k)` in `R^(2k+1)`. -/
theorem triAntiprism_code {k s : ℕ} {W : Fin k → Fin k → ZOmega}
    (hs : 1 ≤ s) (hW : IsButson3Weighing k s W) :
    ∃ X : Fin (6 * k) → Fin (2 * k + 1) → ℝ,
      IsSphericalCode (2 * k + 1) (6 * k) (tStarSimplex 2 s) X := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht0 : 0 ≤ tStarSimplex 2 (s : ℝ) := (tStarSimplex_pos (by norm_num) hsR).le
  have ht1 : 0 ≤ 1 - tStarSimplex 2 (s : ℝ) := by
    linarith [tStarSimplex_lt_one (m := 2) (s := s) (by norm_num) hsR]
  have hcard : Fintype.card (Fin (6 * k)) ≤ Fintype.card (TriAntiprismIdx k) := by
    rw [Fintype.card_fin, card_triAntiprismIdx]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => complexPairToReal (triAntiprismVec W s (e i)), ?_, ?_⟩
  · intro idx
    rw [eucDot_complexPairToReal]
    rcases e idx with ⟨layer, i, a⟩
    cases layer
    · unfold realDotC triAntiprismVec
      simp only
      have hsum : (∑ m : Fin k,
          ((if m = i then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) else 0) *
            star (if m = i then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) else 0)).re) =
          1 - tStarSimplex 2 s := by
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hmul : (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) *
              ((starRingEnd ℂ) (omegaC ^ (a : ℕ)) * (Real.sqrt (1 - tStarSimplex 2 s) : ℂ)) =
              ((Real.sqrt (1 - tStarSimplex 2 s) * Real.sqrt (1 - tStarSimplex 2 s) : ℝ) : ℂ) := by
            have ho : omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ)) = 1 :=
              omegaC_pow_mul_star a
            calc
              (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) *
                  ((starRingEnd ℂ) (omegaC ^ (a : ℕ)) * (Real.sqrt (1 - tStarSimplex 2 s) : ℂ))
                  = ((Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * (Real.sqrt (1 - tStarSimplex 2 s) : ℂ)) *
                    (omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ))) := by ring
              _ = ((Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * (Real.sqrt (1 - tStarSimplex 2 s) : ℂ)) * 1 := by
                    rw [ho]
              _ = ((Real.sqrt (1 - tStarSimplex 2 s) * Real.sqrt (1 - tStarSimplex 2 s) : ℝ) : ℂ) := by
                    simp
          rw [hmul, Complex.ofReal_re, Real.mul_self_sqrt ht1]
        · intro m _ hm; simp [hm]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hsum, Real.mul_self_sqrt ht0]; ring
    · unfold realDotC triAntiprismVec
      simp only
      set r : ℝ := Real.sqrt (1 - tStarSimplex 2 s) / Real.sqrt s
      have hr2 : r * r * (s : ℝ) = 1 - tStarSimplex 2 s := tri_r2_eq hs
      have hsumC : (∑ m : Fin k,
          (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W i m).toComplex *
            star (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W i m).toComplex))) =
          ((r * r * (s : ℝ) : ℝ) : ℂ) := by
        have hterm : ∀ m : Fin k,
            -((r : ℂ)) * omegaC ^ (a : ℕ) * (W i m).toComplex *
              star (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W i m).toComplex) =
            ((r * r : ℝ) : ℂ) * ((W i m).toComplex * star (W i m).toComplex) := by
          intro m
          simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
          have ho : omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ)) = 1 :=
            omegaC_pow_mul_star a
          calc
            -(r : ℂ) * omegaC ^ (a : ℕ) * (W i m).toComplex *
                ((starRingEnd ℂ) (W i m).toComplex * ((starRingEnd ℂ) (omegaC ^ (a : ℕ)) * -(r : ℂ)))
                = ((r : ℂ) * (r : ℂ)) * (omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ))) *
                  ((W i m).toComplex * (starRingEnd ℂ) (W i m).toComplex) := by ring
            _ = ((r : ℂ) * (r : ℂ)) * 1 *
                  ((W i m).toComplex * (starRingEnd ℂ) (W i m).toComplex) := by rw [ho]
            _ = ((r * r : ℝ) : ℂ) * ((W i m).toComplex * (starRingEnd ℂ) (W i m).toComplex) := by
                  simp
        simp_rw [hterm, ← Finset.mul_sum, gram_complex hW i i]
        simp only [↓reduceIte]; push_cast; ring
      have hsumR : (∑ m : Fin k,
          (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W i m).toComplex *
            star (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W i m).toComplex)).re) = 1 - tStarSimplex 2 s := by
        rw [← Complex.re_sum, hsumC, Complex.ofReal_re, hr2]
      rw [hsumR, neg_mul_neg, Real.mul_self_sqrt ht0]; ring
  · intro idx1 idx2 hij
    rw [eucDot_complexPairToReal]
    have hxy : e idx1 ≠ e idx2 := fun h => hij (e.injective h)
    have hcross : ∀ (j l : Fin k) (a b : Fin 3),
        realDotC (triAntiprismVec W s (false, j, a)) (triAntiprismVec W s (true, l, b)) ≤
          tStarSimplex 2 s := by
      intro j l a b
      unfold realDotC triAntiprismVec
      simp only
      set r : ℝ := Real.sqrt (1 - tStarSimplex 2 s) / Real.sqrt s
      have hsum : (∑ m : Fin k,
          ((if m = j then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) else 0) *
            star (-((r : ℂ)) * omegaC ^ (b : ℕ) * (W l m).toComplex)).re) =
          -((1 - tStarSimplex 2 s) / Real.sqrt s) *
            (omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * (W l j).toComplex)).re := by
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
          have hfac : Real.sqrt (1 - tStarSimplex 2 s) * r = (1 - tStarSimplex 2 s) / Real.sqrt s := by
            dsimp only [r]; rw [← mul_div_assoc, Real.mul_self_sqrt ht1]
          have hmul : (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (a : ℕ) *
              ((starRingEnd ℂ) (W l j).toComplex * ((starRingEnd ℂ) (omegaC ^ (b : ℕ)) * -(r : ℂ))) =
              ((-((1 - tStarSimplex 2 s) / Real.sqrt s) : ℝ) : ℂ) *
                (omegaC ^ (a : ℕ) * ((starRingEnd ℂ) (W l j).toComplex *
                  (starRingEnd ℂ) (omegaC ^ (b : ℕ)))) := by
            have hc : ((Real.sqrt (1 - tStarSimplex 2 s) * r : ℝ) : ℂ) =
                (((1 - tStarSimplex 2 s) / Real.sqrt s : ℝ) : ℂ) := by rw [hfac]
            push_cast at hc ⊢
            linear_combination -(omegaC ^ (a : ℕ) * ((starRingEnd ℂ) (W l j).toComplex *
              (starRingEnd ℂ) (omegaC ^ (b : ℕ)))) * hc
          rw [hmul, Complex.re_ofReal_mul]
        · intro m _ hm; simp [hm]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hsum, mul_neg, Real.mul_self_sqrt ht0]
      have hcoeff : 0 ≤ (1 - tStarSimplex 2 (s : ℝ)) / Real.sqrt (s : ℝ) :=
        div_nonneg ht1 (Real.sqrt_nonneg _)
      rcases hW.1 l j with hzero | ⟨c, hc⟩
      · rw [hzero, ZOmega.toComplex_zero, mul_zero, star_zero, mul_zero, Complex.zero_re, mul_zero]
        linarith
      · rw [hc, ZOmega.toComplex_ofExp]
        have hre := neg_omegaC_triple_re_le a b c
        have hbal := tStarSimplex_balance (m := 2) (s := s) (by norm_num) hsR
        have hle : ((1 - tStarSimplex 2 (s : ℝ)) / Real.sqrt (s : ℝ)) *
            (-(omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * omegaC ^ (c : ℕ))).re) ≤
            ((1 - tStarSimplex 2 (s : ℝ)) / Real.sqrt (s : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hre hcoeff
        have hrew : ((1 - tStarSimplex 2 (s : ℝ)) / Real.sqrt (s : ℝ)) * (1 / 2) =
            (1 - tStarSimplex 2 (s : ℝ)) / (2 * Real.sqrt (s : ℝ)) := by ring
        linarith
    rcases h1 : e idx1 with ⟨lx, ix, ax⟩
    rcases h2 : e idx2 with ⟨ly, iy, ay⟩
    rw [h1, h2] at hxy
    cases lx <;> cases ly
    · unfold realDotC triAntiprismVec
      simp only
      by_cases hix : ix = iy
      · subst hix
        have hab : ax ≠ ay := fun h => hxy (by rw [h])
        have hsum : (∑ m : Fin k,
            ((if m = ix then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (ax : ℕ) else 0) *
              star (if m = ix then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (ay : ℕ) else 0)).re) =
            (1 - tStarSimplex 2 s) * (-(1 / 2 : ℝ)) := by
          rw [Finset.sum_eq_single ix]
          · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
            have hmul : (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (ax : ℕ) *
                ((starRingEnd ℂ) (omegaC ^ (ay : ℕ)) * (Real.sqrt (1 - tStarSimplex 2 s) : ℂ)) =
                ((1 - tStarSimplex 2 s : ℝ) : ℂ) *
                  (omegaC ^ (ax : ℕ) * (starRingEnd ℂ) (omegaC ^ (ay : ℕ))) := by
              have hc : (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) =
                  ((1 - tStarSimplex 2 s : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht1]
              linear_combination (omegaC ^ (ax : ℕ) * (starRingEnd ℂ) (omegaC ^ (ay : ℕ))) * hc
            rw [hmul, Complex.re_ofReal_mul]
            exact congrArg ((1 - tStarSimplex 2 s) * ·) (omegaC_pow_re_eq ax ay hab)
          · intro m _ hm; simp [hm]
          · intro hmem; exact absurd (Finset.mem_univ ix) hmem
        rw [hsum, Real.mul_self_sqrt ht0]; linarith
      · have hsum : (∑ m : Fin k,
            ((if m = ix then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (ax : ℕ) else 0) *
              star (if m = iy then (Real.sqrt (1 - tStarSimplex 2 s) : ℂ) * omegaC ^ (ay : ℕ) else 0)).re) = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : m = ix
          · subst hm; simp [hix]
          · simp [hm]
        rw [hsum, zero_add, Real.mul_self_sqrt ht0]
    · exact hcross ix iy ax ay
    · rw [realDotC_symm]; exact hcross iy ix ay ax
    · unfold realDotC triAntiprismVec
      simp only
      set r : ℝ := Real.sqrt (1 - tStarSimplex 2 s) / Real.sqrt s
      have hsumC : (∑ m : Fin k,
          (-((r : ℂ)) * omegaC ^ (ax : ℕ) * (W ix m).toComplex *
            star (-((r : ℂ)) * omegaC ^ (ay : ℕ) * (W iy m).toComplex))) =
          ((r * r : ℝ) : ℂ) * (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) *
            (if ix = iy then (s : ℂ) else 0) := by
        have hterm : ∀ m : Fin k,
            -((r : ℂ)) * omegaC ^ (ax : ℕ) * (W ix m).toComplex *
              star (-((r : ℂ)) * omegaC ^ (ay : ℕ) * (W iy m).toComplex) =
            ((r * r : ℝ) : ℂ) * (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) *
              ((W ix m).toComplex * star (W iy m).toComplex) := by
          intro m
          simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
        simp_rw [hterm, ← Finset.mul_sum, gram_complex hW ix iy]
      rw [← Complex.re_sum, hsumC, neg_mul_neg, Real.mul_self_sqrt ht0]
      by_cases hix : ix = iy
      · subst hix
        have hab : ax ≠ ay := fun h => hxy (by rw [h])
        simp only [↓reduceIte]
        have hr2 : r * r * (s : ℝ) = 1 - tStarSimplex 2 s := tri_r2_eq hs
        have hrew : ((r * r : ℝ) : ℂ) * (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) * (s : ℂ) =
            ((1 - tStarSimplex 2 s : ℝ) : ℂ) * (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) := by
          have hc : ((r * r : ℝ) : ℂ) * (s : ℂ) = ((1 - tStarSimplex 2 s : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hr2]
          linear_combination (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) * hc
        rw [hrew, Complex.re_ofReal_mul, omegaC_pow_re_eq ax ay hab]; linarith
      · simp [hix]

/-! ### Explicit Base Witnesses: `CW(15, 12) = F_3 (x) CW(5, 4)`, `BH(12, 3)`, and `CW(14, 13)` -/

/-- Explicit Paley-3 `CW(5, 4)` matrix over `F_4`. -/
def paley5Matrix (i j : Fin 5) : ZOmega :=
  if i = j then ZOmega.zero
  else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then ZOmega.one
  else
    let d := ((i : ℕ) - 1) ^^^ ((j : ℕ) - 1)
    ZOmega.ofExp ⟨(d - 1) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Explicit Kronecker product `CW(15, 12) = F_3 (x) CW(5, 4)` over `Z[omega]`. -/
def cw15Matrix (i j : Fin 15) : ZOmega :=
  let i1 := (i : ℕ) / 5
  let i2 : Fin 5 := ⟨(i : ℕ) % 5, Nat.mod_lt _ (by norm_num)⟩
  let j1 := (j : ℕ) / 5
  let j2 : Fin 5 := ⟨(j : ℕ) % 5, Nat.mod_lt _ (by norm_num)⟩
  (ZOmega.ofExp ⟨(i1 * j1) % 3, Nat.mod_lt _ (by norm_num)⟩).mul (paley5Matrix i2 j2)

/-- Exact kernel verification of `CW(15, 12) * CW(15, 12)* = 12 * I_15`. -/
theorem cw15_isButson3Weighing : IsButson3Weighing 15 12 cw15Matrix := by
  decide

/-- Certified `90`-point spherical code on `S^30` (`d = 31`) from `CW(15, 12)`. -/
theorem cw15_s30_code :
    ∃ X : Fin 90 → Fin 31 → ℝ, IsSphericalCode 31 90 (tStarSimplex 2 12) X :=
  triAntiprism_code (by norm_num) cw15_isButson3Weighing

private def bh12RowA : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2

private def bh12RowB : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 1

private def bh12RowC : Fin 6 → Fin 3
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 0

private def circ6 (row : Fin 6 → Fin 3) (i j : Fin 6) : ZOmega :=
  ZOmega.ofExp (row ⟨((j : ℕ) + 6 - (i : ℕ)) % 6, Nat.mod_lt _ (by norm_num)⟩)

/-- Explicit 2-block circulant `BH(12, 3)` matrix over `Z[omega]`. -/
def bh12Matrix (i j : Fin 12) : ZOmega :=
  let bi := (i : ℕ) < 6
  let bj := (j : ℕ) < 6
  let ri : Fin 6 := ⟨(i : ℕ) % 6, Nat.mod_lt _ (by norm_num)⟩
  let rj : Fin 6 := ⟨(j : ℕ) % 6, Nat.mod_lt _ (by norm_num)⟩
  if bi then
    if bj then circ6 bh12RowA ri rj else circ6 bh12RowB ri rj
  else
    if bj then circ6 bh12RowC ri rj else circ6 bh12RowA ri rj

theorem bh12_isButson3Weighing : IsButson3Weighing 12 12 bh12Matrix := by
  decide

theorem bh12_s24_code :
    ∃ X : Fin 72 → Fin 25 → ℝ, IsSphericalCode 25 72 (tStarSimplex 2 12) X :=
  triAntiprism_code (by norm_num) bh12_isButson3Weighing

private def chi13 : Fin 13 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0  | ⟨2, _⟩ => 1  | ⟨3, _⟩ => 1  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 0  | ⟨6, _⟩ => 2  | ⟨7, _⟩ => 2  | ⟨8, _⟩ => 0
  | ⟨9, _⟩ => 2  | ⟨10, _⟩ => 1 | ⟨11, _⟩ => 1 | ⟨12, _⟩ => 0

/-- Explicit Paley-3 `CW(14, 13)` matrix over `Z[omega]`. -/
def paley14Matrix (i j : Fin 14) : ZOmega :=
  if i = j then ZOmega.zero
  else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then ZOmega.one
  else
    let d := ((i : ℕ) + 13 - (j : ℕ)) % 13
    ZOmega.ofExp (chi13 ⟨d, Nat.mod_lt _ (by norm_num)⟩)

theorem paley14_isButson3Weighing : IsButson3Weighing 14 13 paley14Matrix := by
  decide

theorem paley14_s28_code :
    ∃ X : Fin 84 → Fin 29 → ℝ, IsSphericalCode 29 84 (tStarSimplex 2 13) X :=
  triAntiprism_code (by norm_num) paley14_isButson3Weighing

/-! ## 5. Exact Rational Bounds and Certification of All 21 Pre-Borisov Benchmark Improvements (7 Standing, 14 Superseded by Borisov 2026) -/

theorem tStar_2_12_bounds :
    (67311 / 1000000 : ℝ) < tStarSimplex 2 12 ∧ tStarSimplex 2 12 < (67312 / 1000000 : ℝ) := by
  rw [tStarSimplex_2_12]
  have h3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem tStar_2_13_bounds :
    (64841 / 1000000 : ℝ) < tStarSimplex 2 13 ∧ tStarSimplex 2 13 < (64842 / 1000000 : ℝ) := by
  rw [tStarSimplex_2_13]
  have h13_lo : (3605551 / 1000000 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h13_hi : Real.sqrt 13 < (3605552 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Helper: strict spherical-code benchmark certificate `exists X on S^(d-1) of size N with max ip < bound`. -/
def BeatsBound (d N : ℕ) (bound : ℝ) : Prop :=
  ∃ (t : ℝ) (X : Fin N → Fin d → ℝ), IsSphericalCode d N t X ∧ t < bound

/-- Group 1 (6 pre-Borisov improvements over Dec 1, 2026 baseline; superseded by Borisov 2026 at
`0.050065921897`): Paley `GW(10, 9; Z_4)` at `(31, 78..80)` and `(+) O_1` at `(32, 80..82)`. -/
theorem records_paleyGW10_six :
    BeatsBound 31 78 (55148342461 / 1000000000000 : ℝ) ∧
    BeatsBound 31 79 (56809635566 / 1000000000000 : ℝ) ∧
    BeatsBound 31 80 (58188224170 / 1000000000000 : ℝ) ∧
    BeatsBound 32 80 (53534514949 / 1000000000000 : ℝ) ∧
    BeatsBound 32 81 (55106618498 / 1000000000000 : ℝ) ∧
    BeatsBound 32 82 (56479375116 / 1000000000000 : ℝ) := by
  obtain ⟨X, hX⟩ := paleyGW10_s30_code
  have ht : (0 : ℝ) ≤ (1 / 19 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 78) ht hX (by omega)
    exact ⟨1 / 19, Y, hY, by norm_num⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 79) ht hX (by omega)
    exact ⟨1 / 19, Y, hY, by norm_num⟩
  · exact ⟨1 / 19, X, hX, by norm_num⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 80) ht hX (by omega)
    exact ⟨1 / 19, Y, hY, by norm_num⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 81) ht hX (by omega)
    exact ⟨1 / 19, Y, hY, by norm_num⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 82) ht hX (by omega)
    exact ⟨1 / 19, Y, hY, by norm_num⟩

/-- Group 2 (3 pre-Borisov improvements over Dec 1, 2026 baseline; superseded by Borisov 2026 at
`0.066432777020`): `CW(15, 12) = F_3 (x) CW(5, 4)` at `(31, 89..90)` and `(+) O_1` at `(32, 92)`. -/
theorem records_cw15_three :
    BeatsBound 31 89 (68505789160 / 1000000000000 : ℝ) ∧
    BeatsBound 31 90 (69720204889 / 1000000000000 : ℝ) ∧
    BeatsBound 32 92 (67962485364 / 1000000000000 : ℝ) := by
  obtain ⟨X, hX⟩ := cw15_s30_code
  have ht : 0 ≤ tStarSimplex 2 12 := (tStarSimplex_pos (by norm_num) (by norm_num)).le
  have hub := tStar_2_12_bounds.2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 89) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
  · exact ⟨tStarSimplex 2 12, X, hX, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 92) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩

/-- Group 3 (5 Dec 1, 2026 improvements: 3 standing at `(26, 72..74)` via `BH(12, 3) (+) O_1`;
2 superseded by Borisov 2026 at `0.067310143292` at `(27, 75..76)` via `(+) O_2`). -/
theorem records_bh12_lifts_five :
    BeatsBound 26 72 (68272873791 / 1000000000000 : ℝ) ∧
    BeatsBound 26 73 (70814987430 / 1000000000000 : ℝ) ∧
    BeatsBound 26 74 (72326656546 / 1000000000000 : ℝ) ∧
    BeatsBound 27 75 (67691814168 / 1000000000000 : ℝ) ∧
    BeatsBound 27 76 (69934817707 / 1000000000000 : ℝ) := by
  obtain ⟨X, hX⟩ := bh12_s24_code
  have ht : 0 ≤ tStarSimplex 2 12 := (tStarSimplex_pos (by norm_num) (by norm_num)).le
  have hub := tStar_2_12_bounds.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 72) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 73) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 74) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 2) (N' := 75) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 2) (N' := 76) ht hX (by omega)
    exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩

/-- Group 4 (7 Dec 1, 2026 improvements: 4 standing at `(30, 83..86)` via `CW(14, 13) (+) O_1`;
3 superseded by Borisov 2026 at `(31, 87..88)` [`0.064837350823`] and `(32, 90)` [`0.064747676842`]). -/
theorem records_paley14_lifts_seven :
    BeatsBound 30 83 (64954325727 / 1000000000000 : ℝ) ∧
    BeatsBound 30 84 (65911111520 / 1000000000000 : ℝ) ∧
    BeatsBound 30 85 (67986542056 / 1000000000000 : ℝ) ∧
    BeatsBound 30 86 (69402034981 / 1000000000000 : ℝ) ∧
    BeatsBound 31 87 (65512044582 / 1000000000000 : ℝ) ∧
    BeatsBound 31 88 (67033314172 / 1000000000000 : ℝ) ∧
    BeatsBound 32 90 (65102747727 / 1000000000000 : ℝ) := by
  obtain ⟨X, hX⟩ := paley14_s28_code
  have ht : 0 ≤ tStarSimplex 2 13 := (tStarSimplex_pos (by norm_num) (by norm_num)).le
  have hub := tStar_2_13_bounds.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 83) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 84) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 85) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 1) (N' := 86) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 2) (N' := 87) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 2) (N' := 88) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
  · obtain ⟨Y, hY⟩ := sphericalCode_orthoplex_lift (r := 3) (N' := 90) ht hX (by omega)
    exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩

/-- Master certificate combining all 21 Dec 1, 2026 pre-Borisov benchmark improvements
(7 standing world records as of Dec 4, 2026 + 14 subsequently superseded by Borisov 2026). -/
theorem all_21_round11_records :
    (BeatsBound 26 72 (68272873791 / 1000000000000 : ℝ) ∧
     BeatsBound 26 73 (70814987430 / 1000000000000 : ℝ) ∧
     BeatsBound 26 74 (72326656546 / 1000000000000 : ℝ) ∧
     BeatsBound 27 75 (67691814168 / 1000000000000 : ℝ) ∧
     BeatsBound 27 76 (69934817707 / 1000000000000 : ℝ)) ∧
    (BeatsBound 30 83 (64954325727 / 1000000000000 : ℝ) ∧
     BeatsBound 30 84 (65911111520 / 1000000000000 : ℝ) ∧
     BeatsBound 30 85 (67986542056 / 1000000000000 : ℝ) ∧
     BeatsBound 30 86 (69402034981 / 1000000000000 : ℝ) ∧
     BeatsBound 31 87 (65512044582 / 1000000000000 : ℝ) ∧
     BeatsBound 31 88 (67033314172 / 1000000000000 : ℝ) ∧
     BeatsBound 32 90 (65102747727 / 1000000000000 : ℝ)) ∧
    (BeatsBound 31 78 (55148342461 / 1000000000000 : ℝ) ∧
     BeatsBound 31 79 (56809635566 / 1000000000000 : ℝ) ∧
     BeatsBound 31 80 (58188224170 / 1000000000000 : ℝ) ∧
     BeatsBound 32 80 (53534514949 / 1000000000000 : ℝ) ∧
     BeatsBound 32 81 (55106618498 / 1000000000000 : ℝ) ∧
     BeatsBound 32 82 (56479375116 / 1000000000000 : ℝ)) ∧
    (BeatsBound 31 89 (68505789160 / 1000000000000 : ℝ) ∧
     BeatsBound 31 90 (69720204889 / 1000000000000 : ℝ) ∧
     BeatsBound 32 92 (67962485364 / 1000000000000 : ℝ)) :=
  ⟨records_bh12_lifts_five, records_paley14_lifts_seven,
   records_paleyGW10_six, records_cw15_three⟩

end TammesRound11Records
