/- The six external moment intervals are [k,k+1]/10^24.
   Multiply the response at r=p/q by q^2 * 10^24, q>0.
   For negative p the mixed term uses the other endpoint. -/
namespace WeilDhReflection
def za : Int := 24336179550666782499798
def zb : Int := -23438561264585052737797
def zc : Int := 22622420116459499566009
def da : Int := 2926709268403157997506861
def db : Int := 2999618503236147954
def dc : Int := -278571541520936390611744

def form (a b c p q e : Int) : Int :=
  (a+e)*p^2 + 2*(b + (if p < 0 then 1-e else e))*p*q + (c+e)*q^2
def D := form da db dc
def Z := form za zb zc

theorem signs : 0 < za ∧ zb+1 < 0 ∧ zb^2 < za*zc ∧
    0 < da ∧ 0 < db ∧ dc+1 < 0 ∧
    0 < Z 0 1 0 ∧ D 0 1 1 < 0 ∧ 0 < Z 1 1 0 ∧ 0 < D 1 1 0 ∧
    D 29 94 1 < 0 ∧ 0 < D (-460) 1491 0 ∧
    0 < Z (-489) 1585 0 ∧ 0 < Z 489 1585 0 ∧
    D (-489) 1585 1 < 0 ∧ 0 < D 489 1585 0 := by decide +kernel

theorem denominator (p q : Int) (left : 29*q < 94*p) (right : 1491*p < 460*q) :
    1585 ≤ q ∧ (q = 1585 → p = 489) := by
  have identity : q = 1491*(94*p-29*q) + 94*(460*q-1491*p) := by omega
  omega

private theorem sq_le_sq_of_pos_le {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have hy : 0 ≤ y := Int.le_trans hx hxy
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hxy hx) (Int.mul_le_mul_of_nonneg_right hxy hy)

private theorem D_pos_1_eq (p q : Int) (hp : 0 < p) :
    D p q 1 = (da + 1) * (p * p) + 2 * (db + 1) * (p * q) + (dc + 1) * (q * q) := by
  have hnot : ¬(p < 0) := by omega
  simp [D, form, hnot, Int.pow_succ, Int.mul_assoc]

private theorem D_neg_1_eq (p q : Int) (hp : 0 < p) :
    D (-p) q 1 = (da + 1) * (p * p) - 2 * db * (p * q) + (dc + 1) * (q * q) := by
  simp [D, form, hp, Int.pow_succ, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  omega

private theorem D_pos_0_eq (p q : Int) (hp : 0 < p) :
    D p q 0 = da * (p * p) + 2 * db * (p * q) + dc * (q * q) := by
  have hnot : ¬(p < 0) := by omega
  simp [D, form, hnot, Int.pow_succ, Int.mul_assoc]

private theorem D_neg_0_eq (p q : Int) (hp : 0 < p) :
    D (-p) q 0 = da * (p * p) - 2 * (db + 1) * (p * q) + dc * (q * q) := by
  simp [D, form, hp, Int.pow_succ, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  omega

theorem global_signs (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    (94*p ≤ 29*q → D p q 1 < 0 ∧ D (-p) q 1 < 0) ∧
    (460*q ≤ 1491*p → 0 < D (-p) q 0 ∧ 0 < D p q 0) := by
  have hda : 0 < da := signs.2.2.2.1
  have hdb : 0 < db := signs.2.2.2.2.1
  have hdc : dc + 1 < 0 := signs.2.2.2.2.2.1
  have hD29 : D 29 94 1 < 0 := signs.2.2.2.2.2.2.2.2.2.2.1
  have hD460 : 0 < D (-460) 1491 0 := signs.2.2.2.2.2.2.2.2.2.2.2.1
  have hpq : 0 < p * q := Int.mul_pos hp hq
  constructor
  · intro h1
    have hdp : D p q 1 < 0 := by
      have hsq : (94 * p) * (94 * p) ≤ (29 * q) * (29 * q) :=
        sq_le_sq_of_pos_le (by omega) h1
      have hmul : (94 * p) * (94 * q) ≤ (29 * q) * (94 * q) :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      have ht1 : (da + 1) * ((94 * p) * (94 * p)) ≤ (da + 1) * ((29 * q) * (29 * q)) :=
        Int.mul_le_mul_of_nonneg_left hsq (by omega)
      have ht2 : (2 * (db + 1)) * ((94 * p) * (94 * q)) ≤ (2 * (db + 1)) * ((29 * q) * (94 * q)) :=
        Int.mul_le_mul_of_nonneg_left hmul (by omega)
      have hscale : (94 * 94) * D p q 1 =
          (da + 1) * ((94 * p) * (94 * p)) +
          (2 * (db + 1)) * ((94 * p) * (94 * q)) +
          (dc + 1) * ((94 * q) * (94 * q)) := by
        rw [D_pos_1_eq p q hp]
        simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
      have hbound : (da + 1) * ((29 * q) * (29 * q)) +
          (2 * (db + 1)) * ((29 * q) * (94 * q)) +
          (dc + 1) * ((94 * q) * (94 * q)) = D 29 94 1 * (q * q) := by
        rw [D_pos_1_eq 29 94 (by omega)]
        simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm]
      have hqq : 0 < q * q := Int.mul_pos hq hq
      have hneg : D 29 94 1 * (q * q) < 0 := Int.mul_neg_of_neg_of_pos hD29 hqq
      have hlt : (94 * 94) * D p q 1 < 0 := by omega
      omega
    have hdm : D (-p) q 1 < 0 := by
      have hdiff : D p q 1 - D (-p) q 1 = 2 * (2 * db + 1) * (p * q) := by
        rw [D_pos_1_eq p q hp, D_neg_1_eq p q hp]
        simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
        omega
      have hpos : 0 < 2 * (2 * db + 1) * (p * q) := Int.mul_pos (by omega) hpq
      omega
    exact ⟨hdp, hdm⟩
  · intro h2
    have hdm : 0 < D (-p) q 0 := by
      have hsq : (460 * q) * (460 * q) ≤ (1491 * p) * (1491 * p) :=
        sq_le_sq_of_pos_le (by omega) h2
      have hmul : (460 * p) * (460 * q) ≤ (460 * p) * (1491 * p) :=
        Int.mul_le_mul_of_nonneg_left h2 (by omega)
      have ht2 : (2 * (db + 1)) * ((460 * p) * (460 * q)) ≤ (2 * (db + 1)) * ((460 * p) * (1491 * p)) :=
        Int.mul_le_mul_of_nonneg_left hmul (by omega)
      have ht3 : (-dc) * ((460 * q) * (460 * q)) ≤ (-dc) * ((1491 * p) * (1491 * p)) :=
        Int.mul_le_mul_of_nonneg_left hsq (by omega)
      have hscale : (460 * 460) * D (-p) q 0 =
          da * ((460 * p) * (460 * p)) -
          (2 * (db + 1)) * ((460 * p) * (460 * q)) -
          (-dc) * ((460 * q) * (460 * q)) := by
        rw [D_neg_0_eq p q hp]
        simp only [Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm]
        omega
      have hbound : da * ((460 * p) * (460 * p)) -
          (2 * (db + 1)) * ((460 * p) * (1491 * p)) -
          (-dc) * ((1491 * p) * (1491 * p)) = D (-460) 1491 0 * (p * p) := by
        rw [D_neg_0_eq 460 1491 (by omega)]
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm]
        omega
      have hpp : 0 < p * p := Int.mul_pos hp hp
      have hpos : 0 < D (-460) 1491 0 * (p * p) := Int.mul_pos hD460 hpp
      have hgt : 0 < (460 * 460) * D (-p) q 0 := by omega
      omega
    have hdp : 0 < D p q 0 := by
      have hdiff : D p q 0 - D (-p) q 0 = 2 * (2 * db + 1) * (p * q) := by
        rw [D_pos_0_eq p q hp, D_neg_0_eq p q hp]
        simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
        omega
      have hpos : 0 < 2 * (2 * db + 1) * (p * q) := Int.mul_pos (by omega) hpq
      omega
    exact ⟨hdm, hdp⟩

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    exact h

private theorem quad_complete (a b c p q : Int) :
    a * (a * (p * p) + 2 * b * (p * q) + c * (q * q)) =
    (a * p + b * q) * (a * p + b * q) + (a * c - b * b) * (q * q) := by
  have h1 : (a * p) * (a * p) = a * (a * (p * p)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h2 : (a * p) * (b * q) = a * (b * (p * q)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h3 : (b * q) * (a * p) = a * (b * (p * q)) := by
    rw [Int.mul_comm (b * q) (a * p)]
    exact h2
  have h4 : (b * q) * (b * q) = (b * b) * (q * q) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h5 : a * (2 * b * (p * q)) = a * (b * (p * q)) + a * (b * (p * q)) := by
    have : 2 * b = b + b := by omega
    rw [this]
    simp only [Int.add_mul, Int.mul_add]
  have h6 : a * (c * (q * q)) = (a * c) * (q * q) := by
    simp only [Int.mul_assoc]
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
  rw [h1, h2, h3, h4, h5, h6]
  omega

theorem zeta_global_pos (p q : Int) (hq : 0 < q) : 0 < Z p q 0 := by
  have hza : 0 < za := signs.1
  have hzb : zb + 1 < 0 := signs.2.1
  have hdisc : zb ^ 2 < za * zc := signs.2.2.1
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have hpow : zb ^ 2 = zb * zb := by simp [Int.pow_succ]
  if hp : p < 0 then
    have hZ : Z p q 0 = za * (p * p) + 2 * (zb + 1) * (p * q) + zc * (q * q) := by
      simp [Z, form, hp, Int.pow_succ, Int.mul_assoc]
    have hsq : 0 ≤ (za * p + (zb + 1) * q) * (za * p + (zb + 1) * q) := sq_nonneg _
    have hzb_sq : (zb + 1) * (zb + 1) < zb * zb := by
      have hdiff : zb * zb - (zb + 1) * (zb + 1) = -2 * zb - 1 := by
        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
        omega
      omega
    have hdet : 0 < (za * zc - (zb + 1) * (zb + 1)) * (q * q) :=
      Int.mul_pos (by omega) hqq
    have hid := quad_complete za (zb + 1) zc p q
    rw [← hZ] at hid
    have hpos : 0 < za * Z p q 0 := by omega
    if hz : 0 < Z p q 0 then
      exact hz
    else
      have hle : Z p q 0 ≤ 0 := by omega
      have hnp : za * Z p q 0 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
  else
    have hZ : Z p q 0 = za * (p * p) + 2 * zb * (p * q) + zc * (q * q) := by
      simp [Z, form, hp, Int.pow_succ, Int.mul_assoc]
    have hsq : 0 ≤ (za * p + zb * q) * (za * p + zb * q) := sq_nonneg _
    have hdet : 0 < (za * zc - zb * zb) * (q * q) :=
      Int.mul_pos (by omega) hqq
    have hid := quad_complete za zb zc p q
    rw [← hZ] at hid
    have hpos : 0 < za * Z p q 0 := by omega
    if hz : 0 < Z p q 0 then
      exact hz
    else
      have hle : Z p q 0 ≤ 0 := by omega
      have hnp : za * Z p q 0 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega

theorem least_denominator (p q : Int) (hp : 0 < p) (hq : 0 < q)
    (hneg : D (-p) q 0 < 0) (hpos : 0 < D p q 1) :
    1585 ≤ q ∧ (q = 1585 → p = 489) := by
  have hgs := global_signs p q hp hq
  have left : 29 * q < 94 * p := by
    by_cases h : 29 * q < 94 * p
    · exact h
    · have h1 : 94 * p ≤ 29 * q := by omega
      have hd1 : D p q 1 < 0 := (hgs.1 h1).1
      omega
  have right : 1491 * p < 460 * q := by
    by_cases h : 1491 * p < 460 * q
    · exact h
    · have h2 : 460 * q ≤ 1491 * p := by omega
      have hd0 : 0 < D (-p) q 0 := (hgs.2 h2).1
      omega
  exact denominator p q left right

#print axioms signs
#print axioms denominator
#print axioms global_signs
#print axioms zeta_global_pos
#print axioms least_denominator
end WeilDhReflection
