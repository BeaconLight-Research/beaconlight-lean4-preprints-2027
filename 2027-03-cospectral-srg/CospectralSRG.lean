/-! Exact graph computations on row-major labels of the four-by-four torus.
    Core Lean, with no external packages. -/
namespace CospectralSRG

abbrev Adj := Nat → Nat → Bool
def vertices := List.range 16

def rook : Adj := fun i j =>
  i != j && (i / 4 == j / 4 || i % 4 == j % 4)

def shrikhande : Adj := fun i j =>
  let x := (i / 4 + 4 - j / 4) % 4
  let y := (i % 4 + 4 - j % 4) % 4
  [1, 3, 4, 12, 5, 15].contains (4*x+y)

def common (g : Adj) (i j : Nat) :=
  vertices.filter (fun k => g i k && g j k)

-- Entries of the matrix product A^2 for the symmetric adjacency matrix.
def squareIdentity (g : Adj) :=
  vertices.all fun i => vertices.all fun j =>
    (g i j == g j i) && !(g i i) &&
    ((common g i j).length == (if i == j then 6 else 2))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem adjacency_squares :
    squareIdentity rook = true ∧ squareIdentity shrikhande = true := by decide

theorem restricted_roots (r : Rat) (h : r*r = 4) : r = 2 ∨ r = -2 := by
  by_cases hp : r = 2
  · exact Or.inl hp
  · right
    have hz : (r-2)*(r+2) = 0 := by grind
    grind

theorem multiplicities (p m : Int) (dim : p+m = 15)
    (trace : 6+2*p-2*m = 0) : p = 6 ∧ m = 9 := by omega

theorem zhou_separation : (32 : Rat) < 576/17 := by decide +kernel

-- The common neighbors of an edge close its two triangles into a
-- quadrilateral. This checks whether the second diagonal is present.
def secondDiagonal (g : Adj) (i j : Nat) : Bool :=
  match common g i j with
  | [a,b] => g a b
  | _ => false

def edgeDiagonals (g : Adj) (expected : Bool) :=
  vertices.all fun i => vertices.all fun j =>
    !(g i j) || (secondDiagonal g i j == expected)

theorem triangle_gluing :
    edgeDiagonals rook true = true ∧ edgeDiagonals shrikhande false = true := by decide

-- Enumerate induced cycles with their smallest vertex first and the
-- smaller of its two cycle neighbors second (one orientation per cycle).
def inducedSquares (g : Adj) : Nat := Id.run do
  let mut n := 0
  for a in vertices do
    for b in vertices.filter (fun b => a < b && g a b) do
      for c in vertices.filter (fun c => a < c && g b c && !(g a c)) do
        for _d in vertices.filter (fun d => b < d && g c d && g d a && !(g b d)) do
          n := n + 1
  return n

theorem induced_four_cycles :
    inducedSquares rook = 36 ∧ inducedSquares shrikhande = 12 := by decide

end CospectralSRG
