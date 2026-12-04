import Erdos19AG23.OrbitData
import Erdos19AG23.MaskAction
import Erdos19AG23.Upper

/-! Each nonroot annotation must strictly decrease the depth and match all
twelve split bits under a plane automorphism. Balanced interval checks
cover every numerical mask. -/
namespace Erdos19AG23
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def linkOK (m : Mask) : Bool :=
  if depth m = 0 then roots.contains m else
    let p := prev m
    decide (depth p < depth m) && (moveMask (generator m) p.val == m.val)

def interval (f : Nat → Bool) : Nat → Nat → Bool
  | 0, a => f a
  | d+1, a => interval f d a && interval f d (a+2^d)

theorem interval_sound (f : Nat → Bool) (d a x : Nat)
    (h : interval f d a) (lo : a ≤ x) (hi : x < a + 2^d) : f x := by
  induction d generalizing a with
  | zero =>
    have : a = x := by simp at hi; omega
    simpa [interval, this] using h
  | succ d ih =>
    simp only [interval, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases lt : x < a+2^d
    · exact ih a h.1 lo lt
    · exact ih _ h.2 (by omega) (by omega)

private def checkNat (x : Nat) := linkOK (Fin.ofNat 4096 x)
private theorem joinIntervals (left : interval f d a) (right : interval f d (a+2^d)) :
    interval f (d+1) a := by simp [interval, left, right]

private theorem checked : interval checkNat 12 0 := by
  iterate 5 (all_goals apply joinIntervals)
  all_goals as_aux_lemma => rfl

theorem links_valid (m : Mask) : linkOK m := by
  have h := interval_sound checkNat 12 0 m.val checked (Nat.zero_le _) m.isLt
  simpa [checkNat, Fin.ofNat, Nat.mod_eq_of_lt m.isLt] using h
end Erdos19AG23
