import Erdos19.Symmetry

/-! The cyclic shift, the second point permutation of the Python certificate,
and the inverse shift. All incidence and block actions are kernel checked. -/
namespace Erdos19
set_option maxRecDepth 10000
set_option maxHeartbeats 0
private def point0 (x : Point) : Point := (#[1,2,3,4,5,6,7,8,9,10,11,12,0] : Array Point)[x.val]!
private def line0 (x : Line) : Line := (#[1,2,3,4,5,6,7,8,9,10,11,12,0] : Array Line)[x.val]!
private def edge0 (x : Edge) : Edge := (#[7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,0,1,2,3,4,5,6] : Array Edge)[x.val]!
def gen0 : Relabel where
  point := point0
  line := line0
  edge := edge0
  inj := by decide
  lines := by decide
  incidence := by decide
  blocks := by decide

private def point1 (x : Point) : Point := (#[0,1,5,3,8,2,10,12,4,9,6,11,7] : Array Point)[x.val]!
private def line1 (x : Line) : Line := (#[0,5,2,7,12,1,9,3,8,6,10,11,4] : Array Line)[x.val]!
private def edge1 (x : Edge) : Edge := (#[0,1,2,3,4,5,6,35,38,41,40,37,36,39,14,18,16,20,15,19,17,49,54,55,52,53,50,51,84,90,87,89,86,88,85,7,12,11,8,13,10,9,63,67,64,68,65,69,66,21,26,27,24,25,22,23,56,61,62,59,60,57,58,42,44,46,48,43,45,47,70,75,76,73,74,71,72,77,80,79,78,83,82,81,28,34,32,30,33,31,29] : Array Edge)[x.val]!
def gen1 : Relabel where
  point := point1
  line := line1
  edge := edge1
  inj := by decide
  lines := by decide
  incidence := by decide
  blocks := by decide

private def point2 (x : Point) : Point := (#[12,0,1,2,3,4,5,6,7,8,9,10,11] : Array Point)[x.val]!
private def line2 (x : Line) : Line := (#[12,0,1,2,3,4,5,6,7,8,9,10,11] : Array Line)[x.val]!
private def edge2 (x : Edge) : Edge := (#[84,85,86,87,88,89,90,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] : Array Edge)[x.val]!
def gen2 : Relabel where
  point := point2
  line := line2
  edge := edge2
  inj := by decide
  lines := by decide
  incidence := by decide
  blocks := by decide

def forward (b : Bool) := if b then gen1 else gen0
def backward (b : Bool) := if b then gen1 else gen2
theorem inverseLine : ∀ (b : Bool) (i : Line), (forward b).line ((backward b).line i) = i := by decide
end Erdos19
