/-
Universal Spectral Flatness & Welch Bound Tools
Standalone core Lean 4.27.0 module (zero external imports, 0 sorry, 0 native_decide).
Proves integer Cauchy-Schwarz spectral flatness and the algebraic core of the
Welch bound directly in core Lean 4 without external library dependencies.
-/

namespace WrittenOnTheWallII.UniversalSpectrumTools

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul_neg]
    omega

/-- Cauchy-Schwarz spectral flatness over `Int`:
    `(∑ x)^2 ≤ length(xs) * ∑ x^2`. -/
theorem spectral_cauchy_schwarz (xs : List Int) :
    listSum xs * listSum xs ≤ (xs.length : Int) * listSumSq xs := by
  induction xs with
  | nil => simp [listSum, listSumSq]
  | cons x rest ih =>
    simp only [listSum, listSumSq, List.length_cons, Int.natCast_add, Int.natCast_one]
    let S := listSum rest
    let Q := listSumSq rest
    let n : Int := (rest.length : Int)
    change (x + S) * (x + S) ≤ (n + 1) * (x * x + Q)
    have hih : S * S ≤ n * Q := ih
    have hn : 0 ≤ n := Int.natCast_nonneg rest.length
    by_cases h0 : n = 0
    · have hlen : rest.length = 0 := by omega
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [S, Q, n, listSum, listSumSq]
    · have hpos : 0 < n := by omega
      have hsq : 0 ≤ (n * x - S) * (n * x - S) := sq_nonneg (n * x - S)
      have hdiff : 0 ≤ n * Q - S * S := by omega
      have hcomb : 0 ≤ n * (n * (x * x) - 2 * x * S + Q) := by
        have hident : n * (n * (x * x) - 2 * x * S + Q) =
            (n * x - S) * (n * x - S) + (n * Q - S * S) := by
          have h1 : n * (n * (x * x) - 2 * x * S + Q) =
              n * (n * (x * x)) - n * (2 * x * S) + n * Q := by
            rw [Int.mul_add, Int.mul_sub]
          have h2 : (n * x - S) * (n * x - S) =
              n * x * (n * x) - n * x * S - S * (n * x) + S * S := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            omega
          have h3 : n * (n * (x * x)) = n * x * (n * x) := by
            rw [Int.mul_assoc, Int.mul_left_comm x n x]
          have h4 : n * (2 * x * S) = n * x * S + S * (n * x) := by
            have h2x : 2 * x * S = x * S + x * S := by
              rw [Int.mul_assoc, Int.two_mul]
            rw [h2x, Int.mul_add, ← Int.mul_assoc, Int.mul_comm S (n * x)]
          omega
        omega
      have hstep : 0 ≤ n * (x * x) - 2 * x * S + Q := by
        by_cases hge : 0 ≤ n * (x * x) - 2 * x * S + Q
        · exact hge
        · have hneg : n * (x * x) - 2 * x * S + Q < 0 := by omega
          have hmul_neg : n * (n * (x * x) - 2 * x * S + Q) < 0 :=
            Int.mul_neg_of_pos_of_neg hpos hneg
          omega
      have hexp1 : (x + S) * (x + S) = x * x + 2 * x * S + S * S := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have hcomm : S * x = x * S := Int.mul_comm S x
        have h2x : 2 * x * S = x * S + x * S := by rw [Int.mul_assoc, Int.two_mul]
        omega
      have hexp2 : (n + 1) * (x * x + Q) = n * (x * x) + n * Q + x * x + Q := by
        rw [Int.add_mul, Int.mul_add, Int.one_mul]
        omega
      omega

/-- Spectral flatness lower bound on `∑ λ_k^2`: if `∑ λ_k = n`, then `n^2 ≤ #D * ∑ λ_k^2`. -/
theorem spectral_energy_lower_bound (lam : List Int) (n : Int) (hsum : listSum lam = n) :
    n * n ≤ (lam.length : Int) * listSumSq lam := by
  rw [← hsum]
  exact spectral_cauchy_schwarz lam

/-- Subtracting `n` unit diagonal entries from total Gram Frobenius energy `n^2 ≤ d * F`
    gives `n * (n - d) ≤ d * offDiag`. -/
theorem welch_offdiag_sum_bound (d n F offDiag : Int)
    (hgram : n * n ≤ d * F) (hsplit : F = n + offDiag) :
    n * (n - d) ≤ d * offDiag := by
  rw [hsplit, Int.mul_add] at hgram
  rw [Int.mul_sub]
  have hcomm : n * d = d * n := Int.mul_comm n d
  omega

/-- Universal Welch bound: from `n * (n - d) ≤ d * (n * (n - 1) * M)` with `n > 0`,
    we obtain `n - d ≤ d * (n - 1) * M`. -/
theorem welch_max_offdiag_bound (d n M : Int) (hn : 0 < n)
    (hoff : n * (n - d) ≤ d * (n * (n - 1) * M)) :
    n - d ≤ d * (n - 1) * M := by
  have h1 : n * (n - d) ≤ n * (d * (n - 1) * M) := by
    have hre : d * (n * (n - 1) * M) = n * (d * (n - 1) * M) := by
      rw [← Int.mul_assoc d (n * (n - 1)) M, ← Int.mul_assoc d n (n - 1),
          Int.mul_comm d n, Int.mul_assoc n d (n - 1), Int.mul_assoc n (d * (n - 1)) M]
    omega
  exact Int.le_of_mul_le_mul_left h1 hn

end WrittenOnTheWallII.UniversalSpectrumTools

#print axioms WrittenOnTheWallII.UniversalSpectrumTools.spectral_cauchy_schwarz
#print axioms WrittenOnTheWallII.UniversalSpectrumTools.spectral_energy_lower_bound
#print axioms WrittenOnTheWallII.UniversalSpectrumTools.welch_offdiag_sum_bound
#print axioms WrittenOnTheWallII.UniversalSpectrumTools.welch_max_offdiag_bound
