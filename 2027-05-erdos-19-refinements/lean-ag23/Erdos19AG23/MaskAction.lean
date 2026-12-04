import Erdos19AG23.Generators

/-! Move mask bits in groups according to their displacement under each generator. -/
namespace Erdos19AG23
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def moveMask (s : Bool) (n : Nat) : Nat :=
  if s then ((n &&& 3072) >>> 7) ||| ((n &&& 448) >>> 6) ||| ((n &&& 512) >>> 4) ||| ((n &&& 16) <<< 2) ||| ((n &&& 32) <<< 3) ||| ((n &&& 8) <<< 4) ||| ((n &&& 4) <<< 7) ||| ((n &&& 3) <<< 10)
  else ((n &&& 3584) >>> 9) ||| ((n &&& 32) >>> 1) ||| ((n &&& 456) >>> 0) ||| ((n &&& 16) <<< 1) ||| ((n &&& 7) <<< 9)
local macro "bit_case" b:term "," j:num "," i:num : tactic =>
  `(tactic| (apply Fin.cases; · change (moveMask $b _).testBit $j = Nat.testBit _ $i; simp +ground [moveMask]))

theorem moveMask_bits (s : Bool) (i : Line) (n : Nat) :
    (moveMask s n).testBit ((forward s).line i).val = n.testBit i.val := by
  cases s <;> revert i
  · bit_case false, 9, 0
    bit_case false, 10, 1
    bit_case false, 11, 2
    bit_case false, 3, 3
    bit_case false, 5, 4
    bit_case false, 4, 5
    bit_case false, 6, 6
    bit_case false, 7, 7
    bit_case false, 8, 8
    bit_case false, 0, 9
    bit_case false, 1, 10
    bit_case false, 2, 11
    exact fun i => i.elim0
  · bit_case true, 10, 0
    bit_case true, 11, 1
    bit_case true, 9, 2
    bit_case true, 7, 3
    bit_case true, 6, 4
    bit_case true, 8, 5
    bit_case true, 0, 6
    bit_case true, 1, 7
    bit_case true, 2, 8
    bit_case true, 5, 9
    bit_case true, 3, 10
    bit_case true, 4, 11
    exact fun i => i.elim0

end Erdos19AG23
