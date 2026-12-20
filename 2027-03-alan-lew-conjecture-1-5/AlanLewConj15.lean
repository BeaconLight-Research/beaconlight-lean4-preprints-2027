import Std

/-! Exact integer checks for the scalar reductions. The finite starts
come from the refined (paired) and upper certificate ledgers. -/
namespace AlanLewConj15
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def starts : Array Nat := #[
  0, 0, 0, 1, 1, 1, 10, 11, 12, 12, 14, 18, 20, 22, 24, 25,
  27, 29, 30, 32, 34, 35, 37, 38, 40, 41, 44, 46, 47, 49, 51, 52,
  53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68, 69, 71, 72, 74, 76,
  77, 78, 80, 81, 83, 84, 85, 87, 89, 92, 94, 96, 97, 99, 101, 102,
  104, 106, 107, 109, 110, 112, 113, 115, 116, 118, 119, 121, 122, 124, 125, 126,
  128, 129, 131, 132, 133, 135, 136, 138, 139, 141, 143, 144, 145, 147, 148, 149,
  151, 152, 154, 155, 156, 158, 159, 161, 162, 163, 165, 166, 168, 169, 170, 172,
  173, 174, 176, 177, 179, 180, 181, 183, 184, 186, 187, 188, 190, 191, 193, 194,
  195, 197, 198, 200, 201, 202, 204, 205, 207, 208, 209, 211, 212, 214, 215, 216,
  218, 219, 220, 222, 223, 225, 226, 227, 229, 230, 232, 233, 234, 236, 237, 239,
  240, 241, 243, 244, 246, 247, 249, 250, 252, 253, 254, 256, 257, 259, 260, 262,
  263, 265, 266, 267, 269, 270, 272, 273, 274, 276, 277, 279, 280, 281, 283, 284,
  285, 287, 288, 290, 291, 292, 294, 295, 297, 298, 299, 301, 302, 303, 305, 306,
  307, 309, 310, 311, 313, 314, 315, 317, 318, 319, 321, 322, 323, 324, 326, 327,
  329, 330, 331, 333, 334, 335, 337, 338, 340, 341, 342, 344, 345, 346, 348, 349,
  350, 352, 353, 354, 356, 357, 358, 359, 361, 362, 363, 365, 366, 367, 369, 370]

theorem finite_ratios : ∀ s : Fin 256, 7 * starts[s.val]! ≤ 12 * s.val := by decide

def certifiedStart (s : Nat) : Nat :=
  if s < 256 then starts[s]! else (103*s+63)/64

theorem uniform_ratio (r : Nat) :
    7 * certifiedStart (r+1) ≤ 12 * (r+1) := by
  unfold certifiedStart
  split
  next h => exact finite_ratios ⟨r+1, h⟩
  next h => omega

theorem cutoff_bound (K r : Nat) (h : K ≤ certifiedStart (r+1)) :
    7*K ≤ 12*(r+1) :=
  Nat.le_trans (Nat.mul_le_mul_left 7 h) (uniform_ratio r)

theorem maximal_row : certifiedStart 14 = 24 ∧ 7*24 = 12*14 := by decide

-- The square-root cutoff written without rounding or real arithmetic.
def small (k n : Nat) : Prop := 4*(n-k)^2 ≤ k^2*(k-1)
instance (k n : Nat) : Decidable (small k n) := inferInstanceAs
  (Decidable (4*(n-k)^2 ≤ k^2*(k-1)))

theorem ten_faces : small 5 10 ∧ ¬ small 5 11 := by decide

def conf : Array (Array Int) := #[
  #[0, 1, 1, 1, 1, 1, 1, -1, -1, -1],
  #[1, 0, 1, 1, 1, -1, -1, 1, 1, -1],
  #[1, 1, 0, 1, -1, 1, -1, 1, -1, 1],
  #[1, 1, 1, 0, -1, -1, 1, -1, 1, 1],
  #[1, 1, -1, -1, 0, 1, 1, 1, 1, -1],
  #[1, -1, 1, -1, 1, 0, 1, 1, -1, 1],
  #[1, -1, -1, 1, 1, 1, 0, -1, 1, 1],
  #[-1, 1, 1, -1, 1, 1, -1, 0, 1, 1],
  #[-1, 1, -1, 1, 1, -1, 1, 1, 0, 1],
  #[-1, -1, 1, 1, -1, 1, 1, 1, 1, 0]]

def entry (i j : Nat) : Int := (conf[i]!)[j]!
def squareEntry (i j : Nat) : Int :=
  ((List.range 10).map (fun t => entry i t * entry t j)).sum

theorem conference : ∀ i j : Fin 10,
    squareEntry i.val j.val = (if i = j then 9 else 0) := by decide

theorem conf_symm : ∀ i j : Fin 10,
    entry i.val j.val = entry j.val i.val := by decide

theorem conf_offdiag_unit : ∀ i j : Fin 10, i ≠ j →
    entry i.val j.val = 1 ∨ entry i.val j.val = -1 := by decide

theorem trace_and_row : ∀ i : Fin 10, entry i.val i.val = 0 ∧
    ((List.range 10).map (entry i.val)).sum = 3 := by decide

theorem equality_five : 5*3 = 10-5+5*4/2 := by decide
theorem extension_barrier (t : Int) (ht : 0 < t) : 4*t-10*t < 0 := by omega

-- x is n-k and b is k(k-1)/2.  The proof keeps both subtractions
-- in the degree hypothesis in Nat; the final AM-GM step uses integers.
theorem ridge_charge (r Δ k x : Nat)
    (h : (r+1)*(Δ-1) ≤ 2*(k-1)) :
    (k*x)*((r+1)*(Δ-1)) ≤ (k*x)*(2*(k-1)) :=
  Nat.mul_le_mul_left (k*x) h

theorem ridge_square (x b : Int) :
    4*b*x ≤ (x+b)*(x+b) := by
  have h : 0 ≤ (x-b)*(x-b) := by
    by_cases hxb : b ≤ x
    · exact Int.mul_nonneg (by omega) (by omega)
    · have hp : 0 ≤ (b-x)*(b-x) := Int.mul_nonneg (by omega) (by omega)
      grind
  grind

theorem theoremC (r Δ k x b : Int)
    (h : (r+1)*(Δ-1) ≤ 2*(k-1)) (hkx : 0 ≤ k*x)
    (hb : 2*b = k*(k-1)) :
    (k*x)*((r+1)*(Δ-1)) ≤ (x+b)*(x+b) := by
  have hstep := Int.mul_le_mul_of_nonneg_left h hkx
  have hi : (k*x)*(2*(k-1)) = 4*b*x := by
    have he := congrArg (fun z : Int => 2*x*z) hb
    grind
  rw [hi] at hstep
  exact Int.le_trans hstep (ridge_square x b)

end AlanLewConj15

#print axioms AlanLewConj15.finite_ratios
#print axioms AlanLewConj15.uniform_ratio
#print axioms AlanLewConj15.cutoff_bound
#print axioms AlanLewConj15.maximal_row
#print axioms AlanLewConj15.ten_faces
#print axioms AlanLewConj15.conference
#print axioms AlanLewConj15.conf_symm
#print axioms AlanLewConj15.conf_offdiag_unit
#print axioms AlanLewConj15.trace_and_row
#print axioms AlanLewConj15.equality_five
#print axioms AlanLewConj15.extension_barrier
#print axioms AlanLewConj15.ridge_charge
#print axioms AlanLewConj15.ridge_square
#print axioms AlanLewConj15.theoremC
