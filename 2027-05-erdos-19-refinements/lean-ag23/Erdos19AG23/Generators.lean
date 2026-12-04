import Erdos19AG23.Symmetry

/-! The generators send (x,y) to (y,x) and (y+1,x+y) modulo three.
The first is an involution. The kernel checks point incidence and block images. -/
namespace Erdos19AG23
set_option maxRecDepth 10000
set_option maxHeartbeats 0
private def gen0 : Relabel where
  point := fun x => (#[0, 3, 6, 1, 4, 7, 2, 5, 8] : Array Point)[x.val]!
  line := fun x => (#[9, 10, 11, 3, 5, 4, 6, 7, 8, 0, 1, 2] : Array Line)[x.val]!
  edge := fun x => (#[36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 12, 13, 14, 15, 20, 23, 21, 22, 16, 18, 19, 17, 24, 26, 25, 27, 28, 29, 31, 30, 32, 35, 34, 33, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : Array Edge)[x.val]!
  inj := by decide
  lines := by decide
  incidence := by decide
  blocks := by decide
private def gen1 : Relabel where
  point := fun x => (#[1, 4, 7, 5, 8, 2, 6, 0, 3] : Array Point)[x.val]!
  line := fun x => (#[10, 11, 9, 7, 6, 8, 0, 1, 2, 5, 3, 4] : Array Line)[x.val]!
  edge := fun x => (#[40, 41, 42, 43, 44, 47, 45, 46, 36, 38, 39, 37, 28, 31, 29, 30, 24, 26, 27, 25, 32, 33, 34, 35, 0, 1, 3, 2, 4, 7, 6, 5, 8, 10, 9, 11, 20, 23, 21, 22, 12, 15, 13, 14, 16, 19, 17, 18] : Array Edge)[x.val]!
  inj := by decide
  lines := by decide
  incidence := by decide
  blocks := by decide
private def inverse1 : Relabel where
  point := fun x => (#[7, 0, 5, 8, 1, 3, 6, 2, 4] : Array Point)[x.val]!
  line := fun x => (#[6, 7, 8, 10, 11, 9, 4, 3, 5, 2, 0, 1] : Array Line)[x.val]!
  edge := fun x => (#[24, 25, 27, 26, 28, 31, 30, 29, 32, 34, 33, 35, 40, 42, 43, 41, 44, 46, 47, 45, 36, 38, 39, 37, 16, 19, 17, 18, 12, 14, 15, 13, 20, 21, 22, 23, 8, 11, 9, 10, 0, 1, 2, 3, 4, 6, 7, 5] : Array Edge)[x.val]!
  inj := by decide
  lines := by decide
  incidence := by decide
  blocks := by decide
def forward (b : Bool) := if b then gen1 else gen0
def backward (b : Bool) := if b then inverse1 else gen0
theorem inverseLine : ∀ (b : Bool) (i : Line), (forward b).line ((backward b).line i) = i := by decide
end Erdos19AG23
