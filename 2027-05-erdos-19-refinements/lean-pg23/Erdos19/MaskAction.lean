import Erdos19.Generators

/-! Move the thirteen split bits in parallel, grouping lines with the same
displacement. The following identity checks the action bit by bit. -/
namespace Erdos19
def moveMask (s : Bool) (n : Nat) : Nat :=
  if s then
    ((n &&& 4096) >>> 8) |||
    ((n &&& 160) >>> 4) |||
    ((n &&& 512) >>> 3) |||
    (n &&& 3333) |||
    ((n &&& 64) <<< 3) |||
    ((n &&& 10) <<< 4) |||
    ((n &&& 16) <<< 8)
  else ((n &&& 4096) >>> 12) ||| ((n &&& 4095) <<< 1)

local macro "bit_case" b:term "," j:num "," i:num : tactic =>
  `(tactic| (apply Fin.cases; · change (moveMask $b _).testBit $j = Nat.testBit _ $i; simp +ground [moveMask]))

theorem moveMask_bits (s : Bool) (i : Line) (n : Nat) :
    (moveMask s n).testBit ((forward s).line i).val = n.testBit i.val := by
  cases s <;> revert i
  · bit_case false, 1, 0
    bit_case false, 2, 1
    bit_case false, 3, 2
    bit_case false, 4, 3
    bit_case false, 5, 4
    bit_case false, 6, 5
    bit_case false, 7, 6
    bit_case false, 8, 7
    bit_case false, 9, 8
    bit_case false, 10, 9
    bit_case false, 11, 10
    bit_case false, 12, 11
    bit_case false, 0, 12
    exact fun i => i.elim0
  · bit_case true, 0, 0
    bit_case true, 5, 1
    bit_case true, 2, 2
    bit_case true, 7, 3
    bit_case true, 12, 4
    bit_case true, 1, 5
    bit_case true, 9, 6
    bit_case true, 3, 7
    bit_case true, 8, 8
    bit_case true, 6, 9
    bit_case true, 10, 10
    bit_case true, 11, 11
    bit_case true, 4, 12
    exact fun i => i.elim0
end Erdos19
