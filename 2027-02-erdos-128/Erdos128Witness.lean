import Std

/-! Exact arithmetic used in the sparse-half certificates. Edge lists
count each unordered edge once. The finite covers are checked separately. -/
namespace Erdos128Witness

def edgeCost (h : List Rat) (edges : List (Nat × Nat)) : Rat :=
  (edges.map fun e => h[e.1]! * h[e.2]!).sum

def pentagon : List (Nat × Nat) :=
  [(0,1), (1,2), (2,3), (3,4), (4,0)]

def pentagonHalf : List Rat := [1/5, 0, 1/5, 0, 1/10]

theorem pentagon_witness :
    pentagonHalf.sum = 1/2 ∧ edgeCost pentagonHalf pentagon = 1/50 := by decide +kernel

-- The sharp A3 face has ambient mass 1/5 on vertices 1,3,4,6,7.
def a3 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),
   (3,6),(3,7),(4,7)]

def a3Half : List Rat := [0, 1/5, 0, 1/5, 1/10, 0, 0, 0]

theorem a3_face_witness :
    a3Half.sum = 1/2 ∧ edgeCost a3Half a3 = 1/50 := by decide +kernel

-- Multiply the mixture bound by 50. The middle coefficient comes
-- from the crossing cost 4/100, the two diagonal ones from 2/100.
theorem crossing_coefficient : (50 : Rat) * (4/100) = 2 := by decide +kernel

theorem two_pentagon_mixture (a b : Rat) (mass : a + b = 1) :
    a*a + 2*a*b + b*b = 1 := by
  calc
    a*a + 2*a*b + b*b = (a+b)*(a+b) := by grind
    _ = 1 := by simp [mass]

theorem universal_comparison :
    (1/50 : Rat) < 2449/100000 ∧ (2449/100000 : Rat) < 491/20000 := by decide +kernel

theorem universal_margins :
    (2449/100000 : Rat) - 1/50 = 449/100000 ∧
    (491/20000 : Rat) - 2449/100000 = 3/50000 := by decide +kernel

end Erdos128Witness
