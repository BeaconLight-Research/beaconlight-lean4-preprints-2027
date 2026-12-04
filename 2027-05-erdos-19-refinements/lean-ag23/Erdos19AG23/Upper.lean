import Erdos19AG23.Index

/-! Each affine orbit has one representative. Its rows below are color classes.
Lean checks that they partition the active blocks, that no point repeats in a
class, and that the number of classes fits the stated formula. -/
namespace Erdos19AG23

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def roots : List Mask := [0, 1, 3, 7, 9, 11, 15, 27, 31, 63, 73, 74, 75, 78, 79, 91, 93, 95, 127, 219, 221, 223, 255, 511, 585, 586, 587, 590, 591, 595, 599, 603, 606, 607, 630, 631, 639, 731, 733, 735, 750, 751, 767, 1023, 1755, 1759, 1774, 1775, 1791, 2047, 4095]

private theorem upper0 : Colorable 0 (indexFormula 0) := by
  refine ⟨[
    [0, 4, 8],
    [12, 16, 20],
    [24, 28, 32],
    [36, 40, 44]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1 : Colorable 1 (indexFormula 1) := by
  refine ⟨[
    [12, 16, 20],
    [24, 28, 32],
    [36, 40, 44],
    [1, 4, 8],
    [2],
    [3]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper3 : Colorable 3 (indexFormula 3) := by
  refine ⟨[
    [12, 16, 20],
    [24, 28, 32],
    [36, 40, 44],
    [1, 5, 8],
    [2, 6],
    [3, 7]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper7 : Colorable 7 (indexFormula 7) := by
  refine ⟨[
    [12, 16, 20],
    [24, 28, 32],
    [3, 7, 11, 36],
    [1, 5, 9, 44],
    [2, 6, 10, 40]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper9 : Colorable 9 (indexFormula 9) := by
  refine ⟨[
    [24, 28, 32],
    [36, 40, 44],
    [1, 4, 8],
    [13, 16, 20],
    [2, 15],
    [3, 14]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper11 : Colorable 11 (indexFormula 11) := by
  refine ⟨[
    [24, 28, 32],
    [36, 40, 44],
    [13, 16, 20],
    [1, 5, 8],
    [2, 6, 15],
    [3, 7, 14]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper15 : Colorable 15 (indexFormula 15) := by
  refine ⟨[
    [24, 28, 32],
    [36, 40, 44],
    [1, 15, 16],
    [2, 5, 11, 20],
    [3, 6, 10, 13],
    [7, 9, 14]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper27 : Colorable 27 (indexFormula 27) := by
  refine ⟨[
    [24, 28, 32],
    [36, 40, 44],
    [1, 7, 8, 18],
    [2, 15, 17, 20],
    [3, 6, 13],
    [5, 14, 19]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper31 : Colorable 31 (indexFormula 31) := by
  refine ⟨[
    [24, 28, 32],
    [36, 40, 44],
    [2, 15, 17, 20],
    [1, 5, 10, 19],
    [3, 6, 11, 13],
    [7, 9, 14, 18]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper63 : Colorable 63 (indexFormula 63) := by
  refine ⟨[
    [3, 5, 10, 24],
    [15, 19, 23, 36],
    [1, 6, 11, 32],
    [2, 7, 9, 28],
    [13, 17, 21, 44],
    [14, 18, 22, 40]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper73 : Colorable 73 (indexFormula 73) := by
  refine ⟨[
    [36, 40, 44],
    [1, 4, 8],
    [13, 16, 20],
    [26, 28, 32],
    [2, 15, 27],
    [3, 14],
    [25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper74 : Colorable 74 (indexFormula 74) := by
  refine ⟨[
    [36, 40, 44],
    [0, 7, 8],
    [13, 16, 20],
    [26, 28, 32],
    [5, 14, 27],
    [6, 15, 25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper75 : Colorable 75 (indexFormula 75) := by
  refine ⟨[
    [36, 40, 44],
    [13, 16, 20],
    [26, 28, 32],
    [1, 7, 8],
    [2, 15, 27],
    [3, 5, 14],
    [6, 25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper78 : Colorable 78 (indexFormula 78) := by
  refine ⟨[
    [36, 40, 44],
    [13, 16, 20],
    [26, 28, 32],
    [0, 7, 11],
    [5, 9, 14],
    [6, 15, 25],
    [10, 27]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper79 : Colorable 79 (indexFormula 79) := by
  refine ⟨[
    [36, 40, 44],
    [13, 16, 20],
    [7, 25, 28],
    [1, 5, 10, 27],
    [6, 14, 32],
    [3, 9, 15, 26],
    [2, 11]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper91 : Colorable 91 (indexFormula 91) := by
  refine ⟨[
    [36, 40, 44],
    [25, 28, 32],
    [1, 7, 8, 18],
    [2, 15, 17, 20],
    [3, 6, 13],
    [5, 19, 26],
    [14, 27]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper93 : Colorable 93 (indexFormula 93) := by
  refine ⟨[
    [36, 40, 44],
    [25, 28, 32],
    [1, 4, 10, 19],
    [2, 11, 20],
    [3, 14, 27],
    [9, 13, 18],
    [15, 17, 26]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper95 : Colorable 95 (indexFormula 95) := by
  refine ⟨[
    [36, 40, 44],
    [25, 28, 32],
    [2, 5, 11, 20],
    [1, 7, 10, 17],
    [3, 13, 27],
    [6, 14, 19],
    [9, 15, 18, 26]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper127 : Colorable 127 (indexFormula 127) := by
  refine ⟨[
    [36, 40, 44],
    [19, 26, 28],
    [1, 6, 11, 32],
    [7, 14, 17, 21],
    [3, 15, 22, 25],
    [2, 5, 10, 27],
    [9, 13, 18, 23]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper219 : Colorable 219 (indexFormula 219) := by
  refine ⟨[
    [36, 40, 44],
    [3, 6, 8, 13],
    [5, 14, 19, 20],
    [1, 27, 30, 32],
    [2, 15, 29],
    [7, 18, 25, 31],
    [17, 26]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper221 : Colorable 221 (indexFormula 221) := by
  refine ⟨[
    [36, 40, 44],
    [3, 4, 9, 14],
    [13, 19, 20, 30],
    [1, 11, 32],
    [17, 26, 31],
    [2, 15, 27, 29],
    [10, 18, 25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper223 : Colorable 223 (indexFormula 223) := by
  refine ⟨[
    [36, 40, 44],
    [2, 5, 11, 20],
    [14, 17, 32],
    [9, 15, 26, 29],
    [1, 6, 10, 19],
    [3, 7, 25, 30],
    [13, 18, 27, 31]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper255 : Colorable 255 (indexFormula 255) := by
  refine ⟨[
    [7, 19, 31, 36],
    [1, 27, 30, 32],
    [2, 6, 10, 40],
    [9, 13, 29, 44],
    [3, 14, 17, 22],
    [5, 11, 21, 26],
    [15, 18, 23, 25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper511 : Colorable 511 (indexFormula 511) := by
  refine ⟨[
    [36, 40, 44],
    [1, 5, 19, 22],
    [2, 7, 11, 29],
    [3, 10, 13, 27],
    [9, 14, 18, 23],
    [15, 17, 26, 34],
    [6, 25, 31, 33],
    [21, 30, 35]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper585 : Colorable 585 (indexFormula 585) := by
  refine ⟨[
    [1, 4, 8],
    [13, 16, 20],
    [26, 28, 32],
    [37, 40, 44],
    [2, 15, 27, 39],
    [3, 14],
    [25],
    [38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper586 : Colorable 586 (indexFormula 586) := by
  refine ⟨[
    [0, 7, 8],
    [13, 16, 20],
    [26, 28, 32],
    [37, 40, 44],
    [5, 14, 27],
    [15, 25, 39],
    [6, 38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper587 : Colorable 587 (indexFormula 587) := by
  refine ⟨[
    [13, 16, 20],
    [26, 28, 32],
    [37, 40, 44],
    [1, 5, 8],
    [2, 15, 27, 39],
    [3, 6, 14],
    [7, 25],
    [38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper590 : Colorable 590 (indexFormula 590) := by
  refine ⟨[
    [13, 16, 20],
    [26, 28, 32],
    [37, 40, 44],
    [0, 6, 9, 15],
    [14, 27, 39],
    [5, 10, 25],
    [7, 11, 38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper591 : Colorable 591 (indexFormula 591) := by
  refine ⟨[
    [13, 16, 20],
    [26, 28, 32],
    [37, 40, 44],
    [3, 5, 14, 27],
    [7, 10, 25],
    [1, 6, 9, 15],
    [11, 38],
    [2, 39]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper595 : Colorable 595 (indexFormula 595) := by
  refine ⟨[
    [12, 17, 20],
    [26, 28, 32],
    [37, 40, 44],
    [2, 6, 8],
    [1, 7, 19, 39],
    [3, 5, 27, 38],
    [18, 25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper599 : Colorable 599 (indexFormula 599) := by
  refine ⟨[
    [12, 17, 20],
    [25, 28, 32],
    [2, 6, 10, 40],
    [1, 5, 9, 44],
    [3, 27, 37],
    [7, 11, 18, 38],
    [19, 26, 39]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper603 : Colorable 603 (indexFormula 603) := by
  refine ⟨[
    [25, 28, 32],
    [37, 40, 44],
    [1, 7, 8, 18],
    [2, 15, 17, 20],
    [3, 6, 13],
    [19, 26, 39],
    [5, 14, 27],
    [38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper606 : Colorable 606 (indexFormula 606) := by
  refine ⟨[
    [25, 28, 32],
    [37, 40, 44],
    [0, 6, 9, 15],
    [5, 14, 19, 20],
    [7, 17, 38],
    [10, 13, 18, 27],
    [11, 26, 39]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper607 : Colorable 607 (indexFormula 607) := by
  refine ⟨[
    [25, 28, 32],
    [37, 40, 44],
    [2, 15, 17, 20],
    [1, 7, 9, 18],
    [3, 6, 11, 13],
    [14, 27, 39],
    [5, 10, 19, 26],
    [38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper630 : Colorable 630 (indexFormula 630) := by
  refine ⟨[
    [27, 28, 32],
    [22, 37, 40],
    [0, 7, 10, 17],
    [6, 9, 12],
    [5, 21, 25, 44],
    [11, 18, 23, 38],
    [19, 26, 39]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper631 : Colorable 631 (indexFormula 631) := by
  refine ⟨[
    [22, 25, 28],
    [10, 18, 26, 40],
    [12, 19, 23, 39],
    [1, 6, 11, 32],
    [9, 37, 44],
    [3, 5, 27, 38],
    [2, 7, 17, 21]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper639 : Colorable 639 (indexFormula 639) := by
  refine ⟨[
    [26, 28, 32],
    [38, 40, 44],
    [1, 7, 9, 18],
    [2, 10, 17, 23],
    [15, 19, 21, 37],
    [3, 6, 11, 13],
    [14, 27, 39],
    [5, 22, 25]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper731 : Colorable 731 (indexFormula 731) := by
  refine ⟨[
    [37, 40, 44],
    [1, 7, 8, 18],
    [2, 15, 17, 20],
    [6, 14, 32],
    [3, 5, 27, 38],
    [13, 19, 31, 39],
    [26, 29],
    [25, 30]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper733 : Colorable 733 (indexFormula 733) := by
  refine ⟨[
    [38, 40, 44],
    [1, 4, 9],
    [13, 19, 20, 30],
    [11, 32, 37],
    [10, 18, 25],
    [3, 14, 27, 39],
    [17, 26, 31],
    [2, 15, 29]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper735 : Colorable 735 (indexFormula 735) := by
  refine ⟨[
    [30, 38, 40],
    [15, 19, 20, 37],
    [14, 27, 29, 32],
    [1, 5, 9, 44],
    [3, 11, 13, 39],
    [6, 10, 25],
    [2, 7, 17, 31],
    [18, 26]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper750 : Colorable 750 (indexFormula 750) := by
  refine ⟨[
    [37, 40, 44],
    [0, 5, 10, 27],
    [15, 16, 21, 26],
    [6, 25, 31, 32],
    [13, 22, 30],
    [7, 11, 29, 38],
    [14, 23, 39],
    [9]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper751 : Colorable 751 (indexFormula 751) := by
  refine ⟨[
    [37, 40, 44],
    [10, 13, 16, 23],
    [1, 6, 11, 32],
    [5, 14, 21, 27],
    [3, 7, 30, 38],
    [15, 22, 25, 29],
    [26, 31, 39],
    [2, 9]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper767 : Colorable 767 (indexFormula 767) := by
  refine ⟨[
    [37, 40, 44],
    [6, 14, 32],
    [5, 9, 26, 31],
    [13, 19, 22, 29],
    [1, 7, 10, 17],
    [3, 15, 25, 39],
    [2, 21, 27, 30],
    [11, 18, 23, 38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1023 : Colorable 1023 (indexFormula 1023) := by
  refine ⟨[
    [2, 6, 10, 40],
    [1, 17, 33, 44],
    [13, 18, 22, 31],
    [7, 21, 25, 30],
    [3, 9, 15, 37],
    [5, 19, 23, 38],
    [14, 27, 35, 39],
    [11, 26, 29, 34]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1755 : Colorable 1755 (indexFormula 1755) := by
  refine ⟨[
    [3, 5, 8, 26],
    [2, 15, 17, 20],
    [27, 31, 32, 37],
    [25, 39, 41, 44],
    [13, 18, 42],
    [7, 14, 19, 29],
    [1, 6, 43],
    [30, 38]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1759 : Colorable 1759 (indexFormula 1759) := by
  refine ⟨[
    [2, 15, 17, 20],
    [11, 26, 29, 32],
    [5, 38, 42, 44],
    [3, 9, 13, 30],
    [1, 10, 18, 43],
    [7, 19, 31, 37],
    [6, 25, 41],
    [14, 27, 39]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1774 : Colorable 1774 (indexFormula 1774) := by
  refine ⟨[
    [0, 5, 10, 27],
    [15, 16, 23, 38],
    [6, 14, 32, 42],
    [9, 13, 29, 44],
    [7, 21, 25, 30],
    [11, 22, 37, 41],
    [26, 31, 39, 43]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1775 : Colorable 1775 (indexFormula 1775) := by
  refine ⟨[
    [1, 7, 10, 16],
    [14, 23, 32],
    [9, 13, 29, 44],
    [2, 6, 11, 21],
    [3, 5, 27, 38],
    [26, 31, 39, 43],
    [22, 25, 30, 41],
    [15, 37, 42]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper1791 : Colorable 1791 (indexFormula 1791) := by
  refine ⟨[
    [1, 6, 11, 32],
    [5, 21, 25, 44],
    [2, 15, 17, 23],
    [3, 7, 9, 37],
    [10, 13, 18, 42],
    [14, 19, 22, 29],
    [26, 31, 39, 43],
    [27, 30, 38, 41]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper2047 : Colorable 2047 (indexFormula 2047) := by
  refine ⟨[
    [1, 17, 33, 44],
    [2, 21, 27, 30],
    [3, 11, 13, 39],
    [18, 22, 25, 41],
    [15, 19, 29, 38],
    [9, 23, 35, 37],
    [6, 14, 34, 43],
    [5, 10, 26, 42],
    [7, 31]
  ], ?_, ?_, ?_⟩ <;> decide

private theorem upper4095 : Colorable 4095 (indexFormula 4095) := by
  refine ⟨[
    [1, 7, 9, 18],
    [2, 5, 21, 47],
    [3, 13, 27, 30],
    [14, 19, 23, 33],
    [15, 17, 26, 34],
    [25, 31, 35, 39],
    [10, 37, 42, 45],
    [6, 11, 38, 41],
    [22, 29, 43, 46]
  ], ?_, ?_, ?_⟩ <;> decide

theorem roots_upper (m : Mask) (h : m ∈ roots) : Colorable m (indexFormula m) := by
  simp only [roots, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upper0
  · exact upper1
  · exact upper3
  · exact upper7
  · exact upper9
  · exact upper11
  · exact upper15
  · exact upper27
  · exact upper31
  · exact upper63
  · exact upper73
  · exact upper74
  · exact upper75
  · exact upper78
  · exact upper79
  · exact upper91
  · exact upper93
  · exact upper95
  · exact upper127
  · exact upper219
  · exact upper221
  · exact upper223
  · exact upper255
  · exact upper511
  · exact upper585
  · exact upper586
  · exact upper587
  · exact upper590
  · exact upper591
  · exact upper595
  · exact upper599
  · exact upper603
  · exact upper606
  · exact upper607
  · exact upper630
  · exact upper631
  · exact upper639
  · exact upper731
  · exact upper733
  · exact upper735
  · exact upper750
  · exact upper751
  · exact upper767
  · exact upper1023
  · exact upper1755
  · exact upper1759
  · exact upper1774
  · exact upper1775
  · exact upper1791
  · exact upper2047
  · exact upper4095

end Erdos19AG23
