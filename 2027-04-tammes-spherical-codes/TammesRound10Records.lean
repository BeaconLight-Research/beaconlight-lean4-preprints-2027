import Mathlib

/-!
# Complex Butson-3 and Paley-3 Triangle Antiprism Spherical Codes

Formal verification in Lean 4 of:
1. The general complex Butson-3 / Paley-3 `k`-triangle antiprism theorem on `S^(2k)`
   (`N = 6k` unit vectors with maximum distinct inner product `t* = (4*sqrt(s) - 1)/(16*s - 1)`
   satisfying `(16*s - 1)*(t*)^2 + 2*t* - 1 = 0`).
2. Exact verification over `Z[omega]` of the 2-block circulant `BH(12, 3)` (`k = 12, s = 12`)
   and its strict improvements over the December 1, 2026 baseline benchmarks on `S^24`
   (`d = 25, N in {69, 70, 71, 72}`; all 4 standing on `spherical-codes.org` as of December 4, 2026).
3. Exact verification over `Z[omega]` of the Paley-3 matrix `CW(14, 13)` (`k = 14, s = 13`)
   and its strict improvements over the December 1, 2026 baseline benchmarks on `S^28`
   (`d = 29, N in {80, 81, 82, 83, 84}`; all 5 standing on `spherical-codes.org` as of December 4, 2026).
4. Exact verification of the rational-Gram antiprism codes on `S^10` (`N = 30, t* = 1/9`)
   and `S^18` (`N = 54, t* = 1/13`), and exact cubic root isolation and margin certificate
   for `5*t^3 + 13*t^2 - t - 1 = 0` on `S^4` (`N = 20`).
-/

namespace TammesRound10Records

/-! ## 1. Eisenstein Integers `Z[omega]` and Embedding into `C` -/

/-- An element `a + b * omega` of the Eisenstein integer ring `Z[omega]`,
where `omega^2 + omega + 1 = 0`. -/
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

/-- Complex conjugation `(a + b * omega)* = a + b * omega^2 = (a - b) - b * omega`. -/
def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩

end ZOmega

/-- Primitive cube root of unity `omega = -1/2 + (sqrt(3)/2) * i` in `C`. -/
noncomputable def omegaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omegaC_re : omegaC.re = -(1 / 2 : ℝ) := rfl
lemma omegaC_im : omegaC.im = Real.sqrt 3 / 2 := rfl

lemma omegaC_sq : omegaC ^ 2 = -1 - omegaC := by
  apply Complex.ext
  · simp [pow_two, Complex.mul_re, omegaC_re, omegaC_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [pow_two, Complex.mul_im, omegaC_re, omegaC_im]
    ring

lemma star_omegaC : star omegaC = -1 - omegaC := by
  apply Complex.ext
  · simp [omegaC_re]
    ring
  · simp [omegaC_im]

lemma omegaC_mul_star : omegaC * star omegaC = 1 := by
  rw [star_omegaC]
  apply Complex.ext
  · simp [Complex.mul_re, omegaC_re, omegaC_im]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [Complex.mul_im, omegaC_re, omegaC_im]
    ring

lemma omegaC_cube : omegaC ^ 3 = 1 := by
  calc
    omegaC ^ 3 = omegaC ^ 2 * omegaC := by ring
    _ = (-1 - omegaC) * omegaC := by rw [omegaC_sq]
    _ = -omegaC - omegaC ^ 2 := by ring
    _ = -omegaC - (-1 - omegaC) := by rw [omegaC_sq]
    _ = 1 := by ring

lemma omegaC_pow_mul_star (a : ℕ) : omegaC ^ a * star (omegaC ^ a) = 1 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, star_mul]
    calc
      omegaC ^ n * omegaC * (star omegaC * star (omegaC ^ n))
          = (omegaC ^ n * star (omegaC ^ n)) * (omegaC * star omegaC) := by ring
      _ = 1 * 1 := by rw [ih, omegaC_mul_star]
      _ = 1 := by ring

lemma omegaC_pow_re_eq (a b : Fin 3) (hab : a ≠ b) :
    (omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ))).re = -(1 / 2 : ℝ) := by
  have hsq : omegaC * omegaC = -1 - omegaC := by rw [← pow_two, omegaC_sq]
  have hstar2 : (-1 - omegaC) * (-1 - omegaC) = omegaC := by
    linear_combination omegaC_sq
  have h12 : omegaC * ((-1 - omegaC) * (-1 - omegaC)) = -1 - omegaC := by
    rw [hstar2, hsq]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · simp [star_omegaC, omegaC_re]; norm_num
  · simp only [pow_zero, one_mul, pow_two, star_mul, star_omegaC]
    rw [hstar2, omegaC_re]
  · simp [omegaC_re]
  · exact absurd rfl hab
  · simp only [pow_one, pow_two, star_mul, star_omegaC]
    rw [h12]
    simp [omegaC_re]; norm_num
  · simp only [pow_zero, star_one, mul_one, pow_two]
    rw [hsq]
    simp [omegaC_re]; norm_num
  · simp only [pow_one, pow_two, star_omegaC]
    rw [hsq, hstar2, omegaC_re]
  · exact absurd rfl hab

lemma neg_omegaC_triple_re_le (a b c : Fin 3) :
    -(omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * omegaC ^ (c : ℕ))).re ≤ (1 / 2 : ℝ) := by
  have hsq : omegaC * omegaC = -1 - omegaC := by rw [← pow_two, omegaC_sq]
  have hre : ∀ r : Fin 3, -(omegaC ^ (r : ℕ)).re ≤ (1 / 2 : ℝ) := by
    intro r
    fin_cases r
    · norm_num
    · simp [omegaC_re]
    · simp only [pow_two]
      rw [hsq]
      simp [omegaC_re]
      norm_num
  have hstar : ∀ d : Fin 3, star (omegaC ^ (d : ℕ)) = omegaC ^ ((3 - (d : ℕ)) % 3) := by
    intro d
    fin_cases d
    · simp
    · simp only [pow_one, Nat.reduceSub, Nat.reduceMod, pow_two]
      rw [star_omegaC, hsq]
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

/-- Ring homomorphism embedding `Z[omega]` into `C`. -/
noncomputable def ZOmega.toComplex (z : ZOmega) : ℂ :=
  (z.a : ℂ) + (z.b : ℂ) * omegaC

lemma ZOmega.toComplex_zero : ZOmega.zero.toComplex = 0 := by
  simp [ZOmega.toComplex, ZOmega.zero]

lemma ZOmega.toComplex_one : ZOmega.one.toComplex = 1 := by
  simp [ZOmega.toComplex, ZOmega.one]

lemma ZOmega.toComplex_ofNat (n : ℕ) : (ZOmega.ofNat n).toComplex = (n : ℂ) := by
  simp [ZOmega.toComplex, ZOmega.ofNat]

lemma ZOmega.toComplex_add (x y : ZOmega) :
    (x.add y).toComplex = x.toComplex + y.toComplex := by
  simp [ZOmega.toComplex, ZOmega.add]
  ring

lemma ZOmega.toComplex_mul (x y : ZOmega) :
    (x.mul y).toComplex = x.toComplex * y.toComplex := by
  simp only [ZOmega.toComplex, ZOmega.mul, Int.cast_sub, Int.cast_mul, Int.cast_add]
  have hsq := omegaC_sq
  linear_combination -(x.b : ℂ) * (y.b : ℂ) * hsq

lemma ZOmega.toComplex_conj (x : ZOmega) :
    x.conj.toComplex = star x.toComplex := by
  simp only [ZOmega.toComplex, ZOmega.conj, Int.cast_sub, Int.cast_neg,
    Complex.star_def, map_add, map_mul, map_intCast]
  have hs : (starRingEnd ℂ) omegaC = -1 - omegaC := star_omegaC
  rw [hs]
  ring

lemma ZOmega.toComplex_ofExp (c : Fin 3) :
    (ZOmega.ofExp c).toComplex = omegaC ^ (c : ℕ) := by
  fin_cases c
  · simp [ZOmega.ofExp, ZOmega.toComplex_one]
  · simp [ZOmega.ofExp, ZOmega.omega, ZOmega.toComplex]
  · simp only [ZOmega.ofExp, ZOmega.omega2, ZOmega.toComplex, Int.cast_neg, Int.cast_one]
    rw [omegaC_sq]
    ring

/-- Kernel-friendly finite sum over `Fin n` in `ZOmega`. -/
def sumFin : {n : ℕ} → (Fin n → ZOmega) → ZOmega
  | 0, _ => ZOmega.zero
  | n + 1, f => (sumFin (fun i : Fin n => f i.castSucc)).add (f (Fin.last n))

lemma toComplex_sumFin : ∀ {n : ℕ} (f : Fin n → ZOmega),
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

/-! ## 2. General Complex Butson-3 / Paley-3 `k`-Triangle Antiprism Theorem -/

/-- Exact contact parameter `t*(s) = (4*sqrt(s) - 1) / (16*s - 1)`. -/
noncomputable def tStar (s : ℝ) : ℝ := (4 * Real.sqrt s - 1) / (16 * s - 1)

lemma tStar_eq_inv {s : ℝ} (hs : 1 ≤ s) : tStar s = 1 / (4 * Real.sqrt s + 1) := by
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hd1 : 16 * s - 1 ≠ 0 := by linarith
  have hd2 : 4 * Real.sqrt s + 1 ≠ 0 := by linarith
  unfold tStar
  rw [div_eq_div_iff hd1 hd2]
  nlinarith

lemma tStar_pos {s : ℝ} (hs : 1 ≤ s) : 0 < tStar s := by
  rw [tStar_eq_inv hs]
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  positivity

lemma tStar_lt_one {s : ℝ} (hs : 1 ≤ s) : tStar s < 1 := by
  rw [tStar_eq_inv hs]
  have hge : 1 ≤ Real.sqrt s := by
    have : Real.sqrt 1 ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
    simpa using this
  rw [div_lt_one (by linarith)]
  linarith

theorem tStar_quadratic {s : ℝ} (hs : 1 ≤ s) :
    (16 * s - 1) * (tStar s) ^ 2 + 2 * tStar s - 1 = 0 := by
  have hinv := tStar_eq_inv hs
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt (by linarith)
  have hd : 4 * Real.sqrt s + 1 ≠ 0 := by linarith
  rw [hinv]
  field_simp [hd]
  nlinarith

lemma tStar_balance {s : ℝ} (hs : 1 ≤ s) :
    (1 - tStar s) / (2 * Real.sqrt s) - tStar s = tStar s := by
  have hinv := tStar_eq_inv hs
  have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
  have hd1 : 2 * Real.sqrt s ≠ 0 := by linarith
  have hd2 : 4 * Real.sqrt s + 1 ≠ 0 := by linarith
  rw [hinv]
  field_simp [hd1, hd2]
  ring

/-- Index set of the `N = 6k` antiprism vertices: layer (`false` = upper, `true` = lower),
triangle index `Fin k`, and triangle vertex `Fin 3`. -/
abbrev AntiprismIdx (k : ℕ) := Bool × Fin k × Fin 3

theorem card_antiprismIdx (k : ℕ) : Fintype.card (AntiprismIdx k) = 6 * k := by
  simp [AntiprismIdx]
  ring

/-- Standard Euclidean inner product on `C^k x R` (isometric to `R^(2k+1)`). -/
noncomputable def realDot {k : ℕ} (u v : (Fin k → ℂ) × ℝ) : ℝ :=
  (∑ j : Fin k, (u.1 j * star (v.1 j)).re) + u.2 * v.2

lemma realDot_symm {k : ℕ} (u v : (Fin k → ℂ) × ℝ) : realDot u v = realDot v u := by
  unfold realDot
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h : star (u.1 j * star (v.1 j)) = v.1 j * star (u.1 j) := by
      simp [mul_comm]
    rw [← h, Complex.star_def, Complex.conj_re]
  · ring

/-- The `6k` vertices of the complex Butson-3 / Paley-3 `k`-triangle antiprism on `S^(2k)`. -/
noncomputable def antiprismVec {k : ℕ} (W : Fin k → Fin k → ZOmega) (s : ℕ) :
    AntiprismIdx k → (Fin k → ℂ) × ℝ
  | (false, j, a) =>
    (fun m => if m = j then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) else 0,
     Real.sqrt (tStar s))
  | (true, l, b) =>
    (fun m => -((Real.sqrt (1 - tStar s) / Real.sqrt s : ℝ) : ℂ) *
      omegaC ^ (b : ℕ) * (W l m).toComplex,
     -Real.sqrt (tStar s))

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

private lemma hr2_eq {s : ℕ} (hs : 1 ≤ s) :
    let r : ℝ := Real.sqrt (1 - tStar s) / Real.sqrt s
    r * r * (s : ℝ) = 1 - tStar s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht1 : 0 ≤ 1 - tStar (s : ℝ) := by linarith [tStar_lt_one hsR]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  dsimp only
  field_simp [hne]
  rw [Real.sq_sqrt ht1, Real.sq_sqrt hs_pos.le]

/-- Every vertex of the `k`-triangle antiprism has exact unit norm on `S^(2k)`. -/
theorem antiprismVec_unit_norm {k s : ℕ} {W : Fin k → Fin k → ZOmega}
    (hs : 1 ≤ s) (hW : IsButson3Weighing k s W) (x : AntiprismIdx k) :
    realDot (antiprismVec W s x) (antiprismVec W s x) = 1 := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht0 : 0 ≤ tStar (s : ℝ) := (tStar_pos hsR).le
  have ht1 : 0 ≤ 1 - tStar (s : ℝ) := by linarith [tStar_lt_one hsR]
  rcases x with ⟨layer, idx, a⟩
  cases layer
  · unfold realDot antiprismVec
    simp only
    have hsum : (∑ m : Fin k,
        ((if m = idx then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) else 0) *
          star (if m = idx then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) else 0)).re) =
        1 - tStar s := by
      rw [Finset.sum_eq_single idx]
      · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hmul : (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) *
            ((starRingEnd ℂ) (omegaC ^ (a : ℕ)) * (Real.sqrt (1 - tStar s) : ℂ)) =
            ((Real.sqrt (1 - tStar s) * Real.sqrt (1 - tStar s) : ℝ) : ℂ) := by
          have ho : omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ)) = 1 :=
            omegaC_pow_mul_star a
          calc
            (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) *
                ((starRingEnd ℂ) (omegaC ^ (a : ℕ)) * (Real.sqrt (1 - tStar s) : ℂ))
                = ((Real.sqrt (1 - tStar s) : ℂ) * (Real.sqrt (1 - tStar s) : ℂ)) *
                  (omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ))) := by ring
            _ = ((Real.sqrt (1 - tStar s) : ℂ) * (Real.sqrt (1 - tStar s) : ℂ)) * 1 := by
                  rw [ho]
            _ = ((Real.sqrt (1 - tStar s) * Real.sqrt (1 - tStar s) : ℝ) : ℂ) := by
                  simp
        rw [hmul, Complex.ofReal_re, Real.mul_self_sqrt ht1]
      · intro m _ hm
        simp [hm]
      · intro h; exact absurd (Finset.mem_univ idx) h
    rw [hsum, Real.mul_self_sqrt ht0]
    ring
  · unfold realDot antiprismVec
    simp only
    set r : ℝ := Real.sqrt (1 - tStar s) / Real.sqrt s
    have hr2 : r * r * (s : ℝ) = 1 - tStar s := hr2_eq hs
    have hsumC : (∑ m : Fin k,
        (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W idx m).toComplex *
          star (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W idx m).toComplex))) =
        ((r * r * (s : ℝ) : ℝ) : ℂ) := by
      have hterm : ∀ m : Fin k,
          -((r : ℂ)) * omegaC ^ (a : ℕ) * (W idx m).toComplex *
            star (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W idx m).toComplex) =
          ((r * r : ℝ) : ℂ) * ((W idx m).toComplex * star (W idx m).toComplex) := by
        intro m
        simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
        have ho : omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ)) = 1 :=
          omegaC_pow_mul_star a
        calc
          -(r : ℂ) * omegaC ^ (a : ℕ) * (W idx m).toComplex *
              ((starRingEnd ℂ) (W idx m).toComplex * ((starRingEnd ℂ) (omegaC ^ (a : ℕ)) * -(r : ℂ)))
              = ((r : ℂ) * (r : ℂ)) * (omegaC ^ (a : ℕ) * (starRingEnd ℂ) (omegaC ^ (a : ℕ))) *
                ((W idx m).toComplex * (starRingEnd ℂ) (W idx m).toComplex) := by ring
          _ = ((r : ℂ) * (r : ℂ)) * 1 *
                ((W idx m).toComplex * (starRingEnd ℂ) (W idx m).toComplex) := by rw [ho]
          _ = ((r * r : ℝ) : ℂ) * ((W idx m).toComplex * (starRingEnd ℂ) (W idx m).toComplex) := by
                simp
      simp_rw [hterm, ← Finset.mul_sum, gram_complex hW idx idx]
      simp only [↓reduceIte]
      push_cast
      ring
    have hsumR : (∑ m : Fin k,
        (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W idx m).toComplex *
          star (-((r : ℂ)) * omegaC ^ (a : ℕ) * (W idx m).toComplex)).re) = 1 - tStar s := by
      rw [← Complex.re_sum, hsumC, Complex.ofReal_re, hr2]
    rw [hsumR, neg_mul_neg, Real.mul_self_sqrt ht0]
    ring

/-- Every pair of distinct vertices in the `k`-triangle antiprism has inner product `<= t*(s)`. -/
theorem antiprismVec_inner_le {k s : ℕ} {W : Fin k → Fin k → ZOmega}
    (hs : 1 ≤ s) (hW : IsButson3Weighing k s W) {x y : AntiprismIdx k} (hxy : x ≠ y) :
    realDot (antiprismVec W s x) (antiprismVec W s y) ≤ tStar s := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht0 : 0 ≤ tStar (s : ℝ) := (tStar_pos hsR).le
  have ht1 : 0 ≤ 1 - tStar (s : ℝ) := by linarith [tStar_lt_one hsR]
  -- Helper for upper vs lower
  have hcross : ∀ (j l : Fin k) (a b : Fin 3),
      realDot (antiprismVec W s (false, j, a)) (antiprismVec W s (true, l, b)) ≤ tStar s := by
    intro j l a b
    unfold realDot antiprismVec
    simp only
    set r : ℝ := Real.sqrt (1 - tStar s) / Real.sqrt s
    have hsum : (∑ m : Fin k,
        ((if m = j then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) else 0) *
          star (-((r : ℂ)) * omegaC ^ (b : ℕ) * (W l m).toComplex)).re) =
        -((1 - tStar s) / Real.sqrt s) *
          (omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * (W l j).toComplex)).re := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal]
        have hfac : Real.sqrt (1 - tStar s) * r = (1 - tStar s) / Real.sqrt s := by
          dsimp only [r]
          rw [← mul_div_assoc, Real.mul_self_sqrt ht1]
        have hmul : (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (a : ℕ) *
            ((starRingEnd ℂ) (W l j).toComplex * ((starRingEnd ℂ) (omegaC ^ (b : ℕ)) * -(r : ℂ))) =
            ((-((1 - tStar s) / Real.sqrt s) : ℝ) : ℂ) *
              (omegaC ^ (a : ℕ) * ((starRingEnd ℂ) (W l j).toComplex *
                (starRingEnd ℂ) (omegaC ^ (b : ℕ)))) := by
          have hc : ((Real.sqrt (1 - tStar s) * r : ℝ) : ℂ) =
              (((1 - tStar s) / Real.sqrt s : ℝ) : ℂ) := by rw [hfac]
          push_cast at hc ⊢
          linear_combination -(omegaC ^ (a : ℕ) * ((starRingEnd ℂ) (W l j).toComplex *
            (starRingEnd ℂ) (omegaC ^ (b : ℕ)))) * hc
        rw [hmul, Complex.re_ofReal_mul]
      · intro m _ hm
        simp [hm]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum, mul_neg, Real.mul_self_sqrt ht0]
    have hcoeff : 0 ≤ (1 - tStar s) / Real.sqrt s := div_nonneg ht1 (Real.sqrt_nonneg _)
    rcases hW.1 l j with hzero | ⟨c, hc⟩
    · rw [hzero, ZOmega.toComplex_zero, mul_zero, star_zero, mul_zero, Complex.zero_re, mul_zero]
      linarith
    · rw [hc, ZOmega.toComplex_ofExp]
      have hre : -(omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * omegaC ^ (c : ℕ))).re ≤ 1 / 2 :=
        neg_omegaC_triple_re_le a b c
      have hbal := tStar_balance hsR
      have hle : ((1 - tStar s) / Real.sqrt s) *
          (-(omegaC ^ (a : ℕ) * star (omegaC ^ (b : ℕ) * omegaC ^ (c : ℕ))).re) ≤
          ((1 - tStar s) / Real.sqrt s) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hre hcoeff
      have hrew : ((1 - tStar s) / Real.sqrt s) * (1 / 2) = (1 - tStar s) / (2 * Real.sqrt s) := by
        ring
      linarith
  rcases x with ⟨lx, ix, ax⟩
  rcases y with ⟨ly, iy, ay⟩
  cases lx <;> cases ly
  · -- Upper vs Upper
    unfold realDot antiprismVec
    simp only
    by_cases hij : ix = iy
    · subst hij
      have hab : ax ≠ ay := fun h => hxy (by rw [h])
      have hsum : (∑ m : Fin k,
          ((if m = ix then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (ax : ℕ) else 0) *
            star (if m = ix then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (ay : ℕ) else 0)).re) =
          (1 - tStar s) * (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_eq_single ix]
        · simp only [↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hmul : (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (ax : ℕ) *
              ((starRingEnd ℂ) (omegaC ^ (ay : ℕ)) * (Real.sqrt (1 - tStar s) : ℂ)) =
              ((1 - tStar s : ℝ) : ℂ) *
                (omegaC ^ (ax : ℕ) * (starRingEnd ℂ) (omegaC ^ (ay : ℕ))) := by
            have hc : (Real.sqrt (1 - tStar s) : ℂ) * (Real.sqrt (1 - tStar s) : ℂ) =
                ((1 - tStar s : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht1]
            linear_combination (omegaC ^ (ax : ℕ) * (starRingEnd ℂ) (omegaC ^ (ay : ℕ))) * hc
          rw [hmul, Complex.re_ofReal_mul]
          exact congrArg ((1 - tStar s) * ·) (omegaC_pow_re_eq ax ay hab)
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ ix) h
      rw [hsum, Real.mul_self_sqrt ht0]
      linarith
    · have hsum : (∑ m : Fin k,
          ((if m = ix then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (ax : ℕ) else 0) *
            star (if m = iy then (Real.sqrt (1 - tStar s) : ℂ) * omegaC ^ (ay : ℕ) else 0)).re) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m = ix
        · subst hm; simp [hij]
        · simp [hm]
      rw [hsum, zero_add, Real.mul_self_sqrt ht0]
  · -- Upper vs Lower
    exact hcross ix iy ax ay
  · -- Lower vs Upper
    rw [realDot_symm]
    exact hcross iy ix ay ax
  · -- Lower vs Lower
    unfold realDot antiprismVec
    simp only
    set r : ℝ := Real.sqrt (1 - tStar s) / Real.sqrt s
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
        push_cast
        ring
      simp_rw [hterm, ← Finset.mul_sum, gram_complex hW ix iy]
    rw [← Complex.re_sum, hsumC, neg_mul_neg, Real.mul_self_sqrt ht0]
    by_cases hij : ix = iy
    · subst hij
      have hab : ax ≠ ay := fun h => hxy (by rw [h])
      simp only [↓reduceIte]
      have hr2 : r * r * (s : ℝ) = 1 - tStar s := hr2_eq hs
      have hrew : ((r * r : ℝ) : ℂ) * (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) * (s : ℂ) =
          ((1 - tStar s : ℝ) : ℂ) * (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) := by
        have hc : ((r * r : ℝ) : ℂ) * (s : ℂ) = ((1 - tStar s : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hr2]
        linear_combination (omegaC ^ (ax : ℕ) * star (omegaC ^ (ay : ℕ))) * hc
      rw [hrew, Complex.re_ofReal_mul, omegaC_pow_re_eq ax ay hab]
      linarith
    · simp [hij]

/-- Vertex-deletion corollary: any `N <= 6k` yields an `N`-point spherical code on `S^(2k)`
with maximum inner product at most `t*(s)`. -/
theorem antiprism_subcode {k s N : ℕ} {W : Fin k → Fin k → ZOmega}
    (hs : 1 ≤ s) (hW : IsButson3Weighing k s W) (hN : N ≤ 6 * k) :
    ∃ X : Fin N → (Fin k → ℂ) × ℝ,
      (∀ i, realDot (X i) (X i) = 1) ∧
      (∀ i j, i ≠ j → realDot (X i) (X j) ≤ tStar s) := by
  have hcard : Fintype.card (Fin N) ≤ Fintype.card (AntiprismIdx k) := by
    rw [Fintype.card_fin, card_antiprismIdx]
    exact hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun i => antiprismVec W s (e i), ?_, ?_⟩
  · intro i
    exact antiprismVec_unit_norm hs hW (e i)
  · intro i j hij
    exact antiprismVec_inner_le hs hW (fun h => hij (e.injective h))

/-- Tight-frame collapse `k^2 = 4*s` with `1 <= s <= k` and `s = k -> 3 | k` occurs
exclusively at `(k, s) = (2, 1)`. -/
theorem butson3_tight_frame_collapse_unique (k s : ℕ) (hk : 2 ≤ k) (hs1 : 1 ≤ s)
    (hsk : s ≤ k) (hbh : s = k → 3 ∣ k) :
    k ^ 2 = 4 * s ↔ (k, s) = (2, 1) := by
  simp only [Prod.mk.injEq]
  constructor
  · intro h
    have hle : k ≤ 4 := by
      by_contra! hgt
      have : 4 * k < k * k := Nat.mul_lt_mul_of_pos_right hgt (by omega)
      rw [pow_two] at h
      omega
    interval_cases k
    · have : s = 1 := by omega
      exact ⟨rfl, this⟩
    · omega
    · have hs4 : s = 4 := by omega
      have hdiv := hbh hs4
      omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-! ## 3. Exact Verification of `BH(12, 3)` (`S^24`, `d = 25`, `N in {69, 70, 71, 72}`) -/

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

/-- Exact kernel verification of `W * W* = 12 * I_12` over `Z[omega]`. -/
theorem bh12_isButson3Weighing : IsButson3Weighing 12 12 bh12Matrix := by
  decide

theorem tStar_12_eq : tStar 12 = (8 * Real.sqrt 3 - 1) / 191 := by
  unfold tStar
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h12]
  ring

theorem tStar_12_quadratic : 191 * (tStar 12) ^ 2 + 2 * tStar 12 - 1 = 0 := by
  have h := tStar_quadratic (s := 12) (by norm_num)
  linarith

theorem tStar_12_bounds :
    (67311 / 1000000 : ℝ) < tStar 12 ∧ tStar 12 < (67312 / 1000000 : ℝ) := by
  rw [tStar_12_eq]
  have h3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- `t*(12) < 0.067312` strictly beats all four Dec 1, 2026 baseline benchmarks for `d = 25, N in {69..72}` (all 4 standing as of Dec 4, 2026). -/
theorem record_d25_beats_benchmarks :
    tStar 12 < (67312 / 1000000 : ℝ) ∧
    (67312 / 1000000 : ℝ) < (68627665916 / 1000000000000 : ℝ) ∧
    (68627665916 / 1000000000000 : ℝ) < (70498203367 / 1000000000000 : ℝ) ∧
    (70498203367 / 1000000000000 : ℝ) < (71653670437 / 1000000000000 : ℝ) ∧
    (71653670437 / 1000000000000 : ℝ) < (73123871178 / 1000000000000 : ℝ) := by
  refine ⟨tStar_12_bounds.2, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Certified existence of all four record-breaking spherical codes on `S^24` (`N = 69, 70, 71, 72`). -/
theorem record_s24_codes :
    ∀ N ∈ ({69, 70, 71, 72} : Finset ℕ),
      ∃ X : Fin N → (Fin 12 → ℂ) × ℝ,
        (∀ i, realDot (X i) (X i) = 1) ∧
        (∀ i j, i ≠ j → realDot (X i) (X j) < (67312 / 1000000 : ℝ)) := by
  intro N hN
  have hle : N ≤ 6 * 12 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨X, hnorm, hip⟩ := antiprism_subcode (by norm_num) bh12_isButson3Weighing hle
  exact ⟨X, hnorm, fun i j hij => lt_of_le_of_lt (hip i j hij) tStar_12_bounds.2⟩

/-! ## 4. Exact Verification of Paley-3 `CW(14, 13)` (`S^28`, `d = 29`, `N in {80, 81, 82, 83, 84}`) -/

/-- Cubic character `chi : F_13* -> {0, 1, 2}` with primitive root `2` (`chi(2^r) = r mod 3`). -/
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

/-- Exact kernel verification of `W * W* = 13 * I_14` over `Z[omega]`. -/
theorem paley14_isButson3Weighing : IsButson3Weighing 14 13 paley14Matrix := by
  decide

theorem tStar_13_eq : tStar 13 = (4 * Real.sqrt 13 - 1) / 207 := by
  unfold tStar
  norm_num

theorem tStar_13_quadratic : 207 * (tStar 13) ^ 2 + 2 * tStar 13 - 1 = 0 := by
  have h := tStar_quadratic (s := 13) (by norm_num)
  linarith

theorem tStar_13_bounds :
    (64841 / 1000000 : ℝ) < tStar 13 ∧ tStar 13 < (64842 / 1000000 : ℝ) := by
  rw [tStar_13_eq]
  have h13_lo : (3605551 / 1000000 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h13_hi : Real.sqrt 13 < (3605552 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- `t*(13) < 0.064842` strictly beats all five Dec 1, 2026 baseline benchmarks for `d = 29, N in {80..84}` (all 5 standing as of Dec 4, 2026). -/
theorem record_d29_beats_benchmarks :
    tStar 13 < (64842 / 1000000 : ℝ) ∧
    (64842 / 1000000 : ℝ) < (65598673678 / 1000000000000 : ℝ) ∧
    (65598673678 / 1000000000000 : ℝ) < (66870334612 / 1000000000000 : ℝ) ∧
    (66870334612 / 1000000000000 : ℝ) < (68320020913 / 1000000000000 : ℝ) ∧
    (68320020913 / 1000000000000 : ℝ) < (70354694071 / 1000000000000 : ℝ) ∧
    (70354694071 / 1000000000000 : ℝ) < (72017737577 / 1000000000000 : ℝ) := by
  refine ⟨tStar_13_bounds.2, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Certified existence of all five record-breaking spherical codes on `S^28` (`N = 80..84`). -/
theorem record_s28_codes :
    ∀ N ∈ ({80, 81, 82, 83, 84} : Finset ℕ),
      ∃ X : Fin N → (Fin 14 → ℂ) × ℝ,
        (∀ i, realDot (X i) (X i) = 1) ∧
        (∀ i j, i ≠ j → realDot (X i) (X j) < (64842 / 1000000 : ℝ)) := by
  intro N hN
  have hle : N ≤ 6 * 14 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨X, hnorm, hip⟩ := antiprism_subcode (by norm_num) paley14_isButson3Weighing hle
  exact ⟨X, hnorm, fun i j hij => lt_of_le_of_lt (hip i j hij) tStar_13_bounds.2⟩

/-! ## 5. Rational-Gram Antiprism Codes (`S^10, N=30` and `S^18, N=54`) & `S^4, N=20` Cubic -/

/-- Explicit Paley-3 `CW(5, 4)` matrix over `F_4` (`S^10, N = 30, t* = 1/9`). -/
def paley5Matrix (i j : Fin 5) : ZOmega :=
  if i = j then ZOmega.zero
  else if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then ZOmega.one
  else
    let d := ((i : ℕ) - 1) ^^^ ((j : ℕ) - 1)
    ZOmega.ofExp ⟨(d - 1) % 3, Nat.mod_lt _ (by norm_num)⟩

theorem paley5_isButson3Weighing : IsButson3Weighing 5 4 paley5Matrix := by
  decide

theorem tStar_4_eq : tStar 4 = (1 / 9 : ℝ) := by
  rw [tStar_eq_inv (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num

theorem rational_code_s10_n30 :
    ∃ X : Fin 30 → (Fin 5 → ℂ) × ℝ,
      (∀ i, realDot (X i) (X i) = 1) ∧
      (∀ i j, i ≠ j → realDot (X i) (X j) ≤ (1 / 9 : ℝ)) := by
  obtain ⟨X, hnorm, hip⟩ := antiprism_subcode (N := 30) (by norm_num) paley5_isButson3Weighing (by omega)
  refine ⟨X, hnorm, fun i j hij => ?_⟩
  have h := hip i j hij
  simpa [tStar_4_eq] using h

/-- Explicit `BH(9, 3) = F_3 tensor F_3` matrix (`S^18, N = 54, t* = 1/13`). -/
def bh9Matrix (i j : Fin 9) : ZOmega :=
  let e := (((i : ℕ) / 3) * ((j : ℕ) / 3) + ((i : ℕ) % 3) * ((j : ℕ) % 3)) % 3
  ZOmega.ofExp ⟨e, Nat.mod_lt _ (by norm_num)⟩

theorem bh9_isButson3Weighing : IsButson3Weighing 9 9 bh9Matrix := by
  decide

theorem tStar_9_eq : tStar 9 = (1 / 13 : ℝ) := by
  rw [tStar_eq_inv (by norm_num)]
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9]
  norm_num

theorem rational_code_s18_n54 :
    ∃ X : Fin 54 → (Fin 9 → ℂ) × ℝ,
      (∀ i, realDot (X i) (X i) = 1) ∧
      (∀ i j, i ≠ j → realDot (X i) (X j) ≤ (1 / 13 : ℝ)) := by
  obtain ⟨X, hnorm, hip⟩ := antiprism_subcode (N := 54) (by norm_num) bh9_isButson3Weighing (by omega)
  refine ⟨X, hnorm, fun i j hij => ?_⟩
  have h := hip i j hij
  simpa [tStar_9_eq] using h

/-- Exact cubic polynomial `5*t^3 + 13*t^2 - t - 1` for the `(5 + 5 + 10)` code on `S^4`. -/
def s4Cubic (t : ℝ) : ℝ := 5 * t ^ 3 + 13 * t ^ 2 - t - 1

private noncomputable def s4CubicShifted (u : ℝ) : ℝ :=
  5 * u ^ 3 + (31 / 2 : ℝ) * u ^ 2 + (15 / 4 : ℝ) * u - (169 / 216 : ℝ)

theorem s4Cubic_strictMonoOn : StrictMonoOn s4Cubic (Set.Ici (1 / 6 : ℝ)) := by
  have hshift : ∀ t : ℝ, s4Cubic t = s4CubicShifted (t - 1 / 6) := by
    intro t
    unfold s4Cubic s4CubicShifted
    ring
  intro x hx y _hy hxy
  change (1 / 6 : ℝ) ≤ x at hx
  rw [hshift x, hshift y]
  unfold s4CubicShifted
  have h0 : 0 ≤ x - 1 / 6 := by linarith
  have hlt : x - 1 / 6 < y - 1 / 6 := by linarith
  gcongr

theorem s4Cubic_isolated_root :
    ∃! t : ℝ, t ∈ Set.Ioo (299385 / 1000000 : ℝ) (299386 / 1000000 : ℝ) ∧ s4Cubic t = 0 := by
  let a : ℝ := 299385 / 1000000
  let b : ℝ := 299386 / 1000000
  have ha_ge : (1 / 6 : ℝ) ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hla : s4Cubic a < 0 := by norm_num [s4Cubic, a]
  have hub : 0 < s4Cubic b := by norm_num [s4Cubic, b]
  have hcont : Continuous s4Cubic := by unfold s4Cubic; fun_prop
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (s4Cubic a) (s4Cubic b) from ⟨hla.le, hub.le⟩)
  have hat : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hla.ne hz)
  have htb : t < b := lt_of_le_of_ne ht.2 (by rintro rfl; exact hub.ne' hz)
  refine ⟨t, ⟨⟨hat, htb⟩, hz⟩, ?_⟩
  intro y hy
  exact s4Cubic_strictMonoOn.injOn (by change (1 / 6 : ℝ) ≤ y; linarith [hy.1.1])
    (ha_ge.trans hat.le) (hy.2.trans hz.symm)

/-- Exact non-contact margin identity for the `A--C` pairs in the `(5 + 5 + 10)` code on `S^4`. -/
theorem s4_ac_margin (t : ℝ) (h1 : (1 / 4 : ℝ) < t) (h2 : t < 1) :
    ((1 + 4 * t) / 5) * ((6 * t - 1) / 5) - ((3 - 8 * t) / 5) ^ 2 > 0 := by
  have hid : ((1 + 4 * t) / 5) * ((6 * t - 1) / 5) - ((3 - 8 * t) / 5) ^ 2 =
      -(2 / 5 : ℝ) * (t - 1) * (4 * t - 1) := by ring
  rw [hid]
  nlinarith

end TammesRound10Records
