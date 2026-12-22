/-!
# BeaconLight Research — Exact Similarity Invariance & Routh–Hurwitz Positivity (Core Lean 4)

Zero-Mathlib, zero-escape Lean 4 formalization certifying that unimodular integer similarity
transforms `P * A * adj(P)` (`det P = 1`) preserve the trace, determinant, and characteristic
polynomial of `2 × 2` integer matrices, and that negative trace with positive determinant
yields strictly positive Routh–Hurwitz polynomial coefficients.

Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/

namespace BeaconLight.NonnormalStability

/-- A `2 × 2` matrix over the integers `Int`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- Trace of a `2 × 2` integer matrix. -/
def tr (M : Mat2) : Int := M.a + M.d

/-- Determinant of a `2 × 2` integer matrix. -/
def det (M : Mat2) : Int := M.a * M.d - M.b * M.c

/-- Matrix product of two `2 × 2` integer matrices. -/
def mul (X Y : Mat2) : Mat2 :=
  { a := X.a * Y.a + X.b * Y.c
    b := X.a * Y.b + X.b * Y.d
    c := X.c * Y.a + X.d * Y.c
    d := X.c * Y.b + X.d * Y.d }

/-- Classical adjugate of a `2 × 2` integer matrix (equals `P⁻¹` when `det P = 1`). -/
def adj2 (P : Mat2) : Mat2 :=
  { a := P.d, b := -P.b, c := -P.c, d := P.a }

/-- Characteristic polynomial `p_A(λ) = λ² - tr(A)λ + det(A)` evaluated at `λ : Int`. -/
def charPoly (A : Mat2) (lam : Int) : Int :=
  lam * lam - tr A * lam + det A

/-- Theorem 1: Trace is cyclic (`tr (A * B) = tr (B * A)`) for all `2 × 2` integer matrices. -/
theorem tr_mul_comm (A B : Mat2) : tr (mul A B) = tr (mul B A) := by
  dsimp [tr, mul]
  grind

/-- Theorem 2: Determinant is multiplicative (`det (A * B) = det A * det B`). -/
theorem det_mul (A B : Mat2) : det (mul A B) = det A * det B := by
  dsimp [det, mul]
  grind

/-- Theorem 3: Unimodular conjugation `P * A * adj2(P)` (`det P = 1`) preserves the trace exactly. -/
theorem tr_conj_unimodular (P A : Mat2) (hP : det P = 1) :
    tr (mul (mul P A) (adj2 P)) = tr A := by
  dsimp [tr, det, mul, adj2] at *
  grind

/-- Theorem 4: Unimodular conjugation `P * A * adj2(P)` (`det P = 1`) preserves the determinant exactly. -/
theorem det_conj_unimodular (P A : Mat2) (hP : det P = 1) :
    det (mul (mul P A) (adj2 P)) = det A := by
  dsimp [det, mul, adj2] at *
  grind

/-- Theorem 5: Unimodular conjugation preserves the exact characteristic polynomial at every `λ`. -/
theorem charpoly_conj_unimodular (P A : Mat2) (hP : det P = 1) (lam : Int) :
    charPoly (mul (mul P A) (adj2 P)) lam = charPoly A lam := by
  dsimp [charPoly]
  rw [tr_conj_unimodular P A hP, det_conj_unimodular P A hP]

/-- Theorem 6: Routh–Hurwitz sign certificate for `2 × 2` matrices (`tr A < 0` and `det A > 0`
yield strictly positive linear and constant characteristic-polynomial coefficients). -/
theorem routh_hurwitz_2x2_positive_coeffs (A : Mat2) (htr : tr A < 0) (hdet : 0 < det A) :
    0 < -tr A ∧ 0 < det A := by
  omega

end BeaconLight.NonnormalStability
