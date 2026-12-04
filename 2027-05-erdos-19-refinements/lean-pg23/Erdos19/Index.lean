import Erdos19.Bounds

namespace Erdos19
/-- The three terms count intact lines, maximum degree, and the incidence
capacity. Each split adds two incidences to the degree at its four points. -/
def splitCount (m : Mask) := ((List.finRange 13).filter (fun i => m.val.testBit i.val)).length

def degreeAt (m : Mask) (p : Point) :=
  4 + 2 * ((List.finRange 13).filter (fun i =>
    m.val.testBit i.val && (linePoints i).contains p)).length

def indexFormula (m : Mask) : Nat :=
  let t := splitCount m
  max (max (13-t) ((13+2*t+2)/3)) (((List.finRange 13).map (degreeAt m)).foldl max 0)
end Erdos19
