/-! Exact certificate for Klein 8-fold test vectors at e = 220 (core Lean only). -/
namespace KleinE220

def units (n : Nat) : List Nat := (List.range n).filter (fun t => Nat.gcd t n == 1 && 0 < t)

/-- Shioda's Hodge criterion for a tuple of residues mod `d`. -/
def hodge (d : Nat) (a : List Nat) : Bool :=
  a.all (fun x => x % d != 0) && a.length % 2 == 0 &&
  (units d).all (fun t => (a.map (fun x => (t * x) % d)).foldl (· + ·) 0 == a.length / 2 * d)

def xi55 : List Nat := [19, 29, 39, 55, 79, 109]
def xi55lift : List Nat := xi55.map (· * 2)

theorem phi110 : (units 110).length = 40 := by decide +kernel
theorem phi220 : (units 220).length = 80 := by decide +kernel
theorem div110_220 : 110 ∣ 220 := by decide
theorem xi55_len : xi55.length ≤ 6 := by decide
theorem xi55_sum : xi55.foldl (· + ·) 0 % 110 = 0 := by decide
theorem xi55_hodge : hodge 110 xi55 = true := by decide +kernel
theorem xi55lift_hodge : hodge 220 xi55lift = true := by decide +kernel
theorem units_reduce : ((units 220).map (· % 110)).all (fun t => (units 110).contains t) = true
    ∧ (units 110).all (fun t => ((units 220).map (· % 110)).contains t) = true := by
  constructor <;> decide +kernel

/-- alpha_0(g) = (1, g, ..., g^9) mod 220. -/
def alpha0 (g : Nat) : List Nat := (List.range 10).map (fun i => g ^ i % 220)

theorem alpha0_hodge_31 : hodge 220 (alpha0 31) = true := by decide +kernel
theorem alpha0_hodge_71 : hodge 220 (alpha0 71) = true := by decide +kernel
theorem alpha0_hodge_91 : hodge 220 (alpha0 91) = true := by decide +kernel
theorem alpha0_hodge_191 : hodge 220 (alpha0 191) = true := by decide +kernel

/-- g = 1 - m mod 220 for m mod 220 in {30,130,150,190}. -/
theorem g_of_m : [30, 130, 150, 190].map (fun m => (220 + 1 - m % 220) % 220) = [191, 91, 71, 31] := by decide

/-! Identity in R_220: count of each symbol. -/
def cnt (l : List Nat) (a : Nat) : Int := ((l.filter (fun x => x % 220 == a)).length : Nat)

def std2 (i : Nat) : List Nat := [i % 220, (110 + i) % 220, (440 - 2 * i % 220) % 220, 110]
def xiT (t : Nat) : List Nat := xi55.map (fun a => 2 * (t * a % 110))

/-- Coefficient of symbol `a` in the right-hand side
 -s(219) + s(201) + s(191) - s(189) + s(181) + xi_(19) + D-part. -/
def rhs (a : Nat) : Int :=
  -(cnt (std2 219) a) + cnt (std2 201) a + cnt (std2 191) a - cnt (std2 189) a + cnt (std2 181) a
  + cnt (xiT 19) a
  + (cnt [1, 219] a + cnt [31, 189] a + cnt [79, 141] a + cnt [109, 111] a)
  - (cnt [38, 182] a + cnt [58, 162] a + cnt [78, 142] a)
  - 2 * cnt [110] a

def identity (g : Nat) : Bool := (List.range 220).all (fun a => cnt (alpha0 g) a == rhs a)

theorem id31 : identity 31 = true := by decide +kernel
theorem id71 : identity 71 = true := by decide +kernel
theorem id91 : identity 91 = true := by decide +kernel
theorem id191 : identity 191 = true := by decide +kernel

end KleinE220

#print axioms KleinE220.phi110
#print axioms KleinE220.phi220
#print axioms KleinE220.div110_220
#print axioms KleinE220.xi55_len
#print axioms KleinE220.xi55_sum
#print axioms KleinE220.xi55_hodge
#print axioms KleinE220.xi55lift_hodge
#print axioms KleinE220.units_reduce
#print axioms KleinE220.alpha0_hodge_31
#print axioms KleinE220.alpha0_hodge_71
#print axioms KleinE220.alpha0_hodge_91
#print axioms KleinE220.alpha0_hodge_191
#print axioms KleinE220.g_of_m
#print axioms KleinE220.id31
#print axioms KleinE220.id71
#print axioms KleinE220.id91
#print axioms KleinE220.id191
