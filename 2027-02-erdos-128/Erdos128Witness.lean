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

-- Headline universal constant 489/20000 = 0.02445 and dense-branch constant 76/3125 = 0.02432.
theorem universal_489_comparison :
    (1/50 : Rat) < 76/3125 ∧
    (76/3125 : Rat) < 489/20000 ∧
    (489/20000 : Rat) < 2449/100000 ∧
    (2449/100000 : Rat) < 27/1024 := by decide +kernel

theorem universal_489_margins :
    (489/20000 : Rat) - 1/50 = 89/20000 ∧
    (2449/100000 : Rat) - 489/20000 = 1/25000 := by decide +kernel

def completionEnvelopeBelowBend (s : Rat) : Rat :=
  s * (1/2 - s) / 2 + 2 * (3/8 - s) * (3/8 - s)

theorem universal_489_thresholds :
    completionEnvelopeBelowBend (3678/10000) < 489/20000 ∧
    4 * (489/20000 : Rat) * (2/3) * (2/3) = 163/3750 ∧
    (163/3750 : Rat) > 2/47 ∧
    2 * (3197/20000 : Rat) > 8 * (489/20000) ∧
    (1/25 : Rat) / (4 * (2/3) * (2/3)) = 9/400 ∧
    (9/400 : Rat) < 76/3125 := by decide +kernel

-- Headline Round 8 universal constant 61/2500 = 0.024400 (D = 46/125 = 0.3680).
theorem universal_61_2500_comparison :
    (1/50 : Rat) < 76/3125 ∧
    (76/3125 : Rat) < 61/2500 ∧
    (61/2500 : Rat) < 489/20000 ∧
    (489/20000 : Rat) < 2449/100000 ∧
    (2449/100000 : Rat) < 27/1024 := by decide +kernel

theorem universal_61_2500_margins :
    (61/2500 : Rat) - 1/50 = 11/2500 ∧
    (489/20000 : Rat) - 61/2500 = 1/20000 ∧
    (2449/100000 : Rat) - 61/2500 = 9/100000 := by decide +kernel

theorem universal_61_2500_thresholds :
    completionEnvelopeBelowBend (46/125) = 12193/500000 ∧
    completionEnvelopeBelowBend (46/125) < 61/2500 ∧
    4 * (61/2500 : Rat) * (2/3) * (2/3) = 244/5625 ∧
    (244/5625 : Rat) > 2/47 ∧
    2 * (3197/20000 : Rat) > 8 * (61/2500) := by decide +kernel

-- Headline Round 9 universal constant 487/20000 = 0.024350 (D = 1473/4000 = 0.368250).
theorem universal_487_20000_comparison :
    (1/50 : Rat) < 76/3125 ∧
    (76/3125 : Rat) < 487/20000 ∧
    (487/20000 : Rat) < 61/2500 ∧
    (61/2500 : Rat) < 489/20000 ∧
    (489/20000 : Rat) < 2449/100000 ∧
    (2449/100000 : Rat) < 27/1024 := by decide +kernel

theorem universal_487_20000_margins :
    (487/20000 : Rat) - 1/50 = 87/20000 ∧
    (61/2500 : Rat) - 487/20000 = 1/20000 ∧
    (489/20000 : Rat) - 487/20000 = 1/10000 ∧
    (2449/100000 : Rat) - 487/20000 = 7/50000 := by decide +kernel

theorem universal_487_20000_thresholds :
    completionEnvelopeBelowBend (1473/4000) = 779187/32000000 ∧
    completionEnvelopeBelowBend (1473/4000) < 487/20000 ∧
    (487/20000 : Rat) - completionEnvelopeBelowBend (1473/4000) = 13/32000000 ∧
    4 * (487/20000 : Rat) * (2/3) * (2/3) = 487/11250 ∧
    (487/11250 : Rat) > 2/47 ∧
    2 * (3197/20000 : Rat) > 8 * (487/20000) := by decide +kernel

-- Headline Round 11 universal constant 241/10000 = 0.024100 (D = 3701/10000 = 0.370100).
theorem universal_241_10000_comparison :
    (1/50 : Rat) < 241/10000 ∧
    (241/10000 : Rat) < 76/3125 ∧
    (76/3125 : Rat) < 487/20000 ∧
    (487/20000 : Rat) < 61/2500 ∧
    (61/2500 : Rat) < 489/20000 ∧
    (489/20000 : Rat) < 2449/100000 ∧
    (2449/100000 : Rat) < 31/1250 ∧
    (31/1250 : Rat) < 27/1024 := by decide +kernel

theorem universal_241_10000_margins :
    (241/10000 : Rat) - 1/50 = 41/10000 ∧
    (487/20000 : Rat) - 241/10000 = 1/4000 ∧
    (2449/100000 : Rat) - 241/10000 = 39/100000 ∧
    (31/1250 : Rat) - 241/10000 = 7/10000 := by decide +kernel

theorem universal_241_10000_thresholds :
    completionEnvelopeBelowBend (3701/10000) = 4817203/200000000 ∧
    completionEnvelopeBelowBend (3701/10000) < 241/10000 ∧
    (241/10000 : Rat) - completionEnvelopeBelowBend (3701/10000) = 2797/200000000 ∧
    4 * (241/10000 : Rat) * (2/3) * (2/3) = 241/5625 ∧
    (241/5625 : Rat) > 2/47 ∧
    (241/5625 : Rat) - 2/47 = 77/264375 ∧
    2 * (3197/20000 : Rat) > 8 * (241/10000) := by decide +kernel

end Erdos128Witness
