import Erdos19AG23.Plane

/-! The elementary bounds count edges through a point and edges in a color class.
Four exceptional configurations can be recognized from the number of split lines
and the degree multiset alone. -/
namespace Erdos19AG23
def splitCount (m : Mask) := ((List.finRange 12).filter (fun i => m.val.testBit i.val)).length
def degreeAt (m : Mask) (p : Point) :=
  4 + ((List.finRange 12).filter (fun i => m.val.testBit i.val && (linePoints i).contains p)).length
def degrees (m : Mask) := (List.finRange 9).map (degreeAt m)
def exceptional (t : Nat) (ds : List Nat) : Bool :=
  t == 1 || (t == 2 && ds.foldl max 0 == 5) ||
  (t == 4 && ds.count 6 == 5) || (t == 7 && ds.count 4 != 0)

def indexFormula (m : Mask) : Nat :=
  let t := splitCount m
  let ds := degrees m
  max ((12 + 2*t + 3) / 4) (ds.foldl max 0) + (if exceptional t ds then 1 else 0)
end Erdos19AG23
