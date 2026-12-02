/-! Klein eightfold at denominator 2046. All arithmetic uses core Lean.
    Rows are numbered 1 through 1023. Column keys are (prime, coset representative). -/
namespace KleinE2046

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def units (d : Nat) : List Nat :=
  (List.range d).filter (fun t => Nat.gcd t d == 1 && 0 < t)

def phi (d : Nat) : Nat := (units d).length

def hodge (d : Nat) (a : List Nat) : Bool :=
  a.all (fun x => x % d != 0) && a.length % 2 == 0 &&
  (units d).all (fun t =>
    a.foldl (fun s x => s + t * x % d) 0 == a.length / 2 * d)

theorem factorization : 2046 = 2 * 3 * 11 * 31 := by decide +kernel

/-- Trial division by all integers in [2,p). -/
def primeTest (p : Nat) : Bool :=
  2 ≤ p && (List.range (p-2)).all (fun k => p % (k+2) != 0)

theorem factors_prime : [2,3,11,31].all primeTest = true := by decide +kernel
theorem phi2046 : phi 2046 = 600 := by decide +kernel
theorem phi1023 : phi 1023 = 600 := by decide +kernel

def alpha (g : Nat) : List Nat := (List.range 10).map (fun j => g ^ j % 2046)
def target := alpha 1535

theorem target_nodup : target.Nodup := by decide +kernel

theorem common_orbit_len :
    [1535,1151,1031,1025].all (fun g => (alpha g).length == target.length) = true := by
  decide +kernel

theorem common_orbit :
    [1535,1151,1031,1025].all (fun g => target.all (fun x => ((alpha g).filter (· == x)).length == 1)) = true := by
  decide +kernel

theorem target_hodge : hodge 2046 target = true := by decide +kernel

structure Term where
  p : Nat
  i : Nat
  coeff : Int

/-- Keep the p=3 representative of the shared midpoint column. -/
def legal (t : Term) : Bool :=
  [2,3,11,31].contains t.p && 0 < t.i && t.i < 2046 / t.p &&
  !(t.p > 3 && 2 * t.i == 2046 / t.p) && t.coeff != 0

def standard (p i : Nat) : List Nat :=
  (List.range p).map (fun j => i + j * (2046 / p)) ++
  [2046 - p*i] ++ (if p == 2 then [1023] else [])

abbrev Entry := Nat × Int

def project (x : Nat) (c : Int) : Entry :=
  if x ≤ 1023 then (x,c) else (2046-x,-c)

def entries (w : List Term) : List Entry :=
  w.flatMap (fun t => (standard t.p t.i).map (fun x => project x t.coeff))

def targetCoord (row : Nat) : Int :=
  target.foldl (fun s x =>
    let a := project x 1
    if a.1 == row then s + a.2 else s) 0

/-- Bisect [lo,lo+2^depth). Each leaf takes one sparse dot product.
    Also check the empty row 0, and check row keys at the leaves. -/
def checkRows : Nat → Nat → List Entry → Bool
  | 0, row, xs =>
    xs.all (fun a => a.1 == row) && xs.foldl (fun s a => s + a.2) 0 == targetCoord row
  | n+1, lo, xs =>
    let mid := lo + 2^n
    let (left, right) := xs.partition (fun a => a.1 < mid)
    checkRows n lo left && checkRows n mid right

def identity (w : List Term) : Bool :=
  w.all legal && checkRows 10 0 (entries w)

/-- Direct sparse integer dot product for `row` over a list of projected entries. -/
def entrySum (row : Nat) (xs : List Entry) : Int :=
  xs.foldl (fun s a => if a.1 == row then s + a.2 else s) 0

/-- Projected integer linear combination `(A x)_row` for witness `w`. -/
def rowSum (w : List Term) (row : Nat) : Int :=
  entrySum row (entries w)

private theorem foldl_sum_shift (xs : List Entry) (acc : Int) :
    xs.foldl (fun s a => s + a.2) acc = acc + xs.foldl (fun s a => s + a.2) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (acc + a.2), ih (0 + a.2)]
    omega

private theorem entrySum_shift (row : Nat) (xs : List Entry) (acc : Int) :
    xs.foldl (fun s a => if a.1 == row then s + a.2 else s) acc = acc + entrySum row xs := by
  unfold entrySum
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    by_cases h : (a.1 == row) = true
    · simp only [h, ↓reduceIte]
      rw [ih (acc + a.2), ih (0 + a.2)]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih acc]

private theorem entrySum_eq_foldl_of_all (row : Nat) (xs : List Entry)
    (hall : xs.all (fun a => a.1 == row) = true) :
    entrySum row xs = xs.foldl (fun s a => s + a.2) 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [entrySum, List.foldl_cons, hall.1, ↓reduceIte]
    rw [entrySum_shift, foldl_sum_shift, ih hall.2]

private theorem entrySum_filter (row : Nat) (p : Entry → Bool) (xs : List Entry)
    (hp : ∀ a, a.1 = row → p a = true) :
    entrySum row (xs.filter p) = entrySum row xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa]
      simp only [entrySum, List.foldl_cons]
      by_cases h : (a.1 == row) = true
      · simp only [h, ↓reduceIte]
        rw [entrySum_shift, entrySum_shift, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih
    · have hpf : p a = false := by
        cases h : p a with
        | false => rfl
        | true => exact absurd h hpa
      rw [List.filter_cons_of_neg (by simp [hpf])]
      have hne : (a.1 == row) = false := by
        cases h : (a.1 == row) with
        | false => rfl
        | true =>
          have heq : a.1 = row := beq_iff_eq.mp h
          exact absurd (hp a heq) hpa
      simp only [entrySum, List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem entrySum_eq_zero_of_forall_ne (row : Nat) (xs : List Entry)
    (hne : ∀ a ∈ xs, a.1 ≠ row) :
    entrySum row xs = 0 := by
  unfold entrySum
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have ha : (a.1 == row) = false := by
      cases h : (a.1 == row) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) (hne a (by simp))
    simp only [List.foldl_cons, ha, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun b hb => hne b (by simp [hb]))

/-- Every entry checked by `checkRows n lo xs` has row index in `[lo, lo + 2^n)`. -/
theorem checkRows_bounds :
    ∀ (n lo : Nat) (xs : List Entry),
      checkRows n lo xs = true →
      ∀ a ∈ xs, lo ≤ a.1 ∧ a.1 < lo + 2 ^ n
  | 0, lo, xs, h, a, ha => by
    simp only [checkRows, Bool.and_eq_true] at h
    have hall := List.all_eq_true.mp h.1 a ha
    have heq : a.1 = lo := beq_iff_eq.mp hall
    omega
  | n + 1, lo, xs, h, a, ha => by
    simp only [checkRows, List.partition_eq_filter_filter, Bool.and_eq_true] at h
    by_cases hlt : a.1 < lo + 2 ^ n
    · have hmem : a ∈ xs.filter (fun b => decide (b.1 < lo + 2 ^ n)) :=
        List.mem_filter.mpr ⟨ha, by simp [hlt]⟩
      have hb := checkRows_bounds n lo _ h.1 a hmem
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      omega
    · have hmem : a ∈ xs.filter (fun b => !decide (b.1 < lo + 2 ^ n)) :=
        List.mem_filter.mpr ⟨ha, by simp [hlt]⟩
      have hb := checkRows_bounds n (lo + 2 ^ n) _ h.2 a hmem
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      omega

/-- Soundness bridge: `checkRows n lo xs = true` implies exact integer equality
    `entrySum row xs = targetCoord row` for every `row ∈ [lo, lo + 2^n)`. -/
theorem checkRows_sound :
    ∀ (n lo : Nat) (xs : List Entry),
      checkRows n lo xs = true →
      ∀ row, lo ≤ row → row < lo + 2 ^ n → entrySum row xs = targetCoord row
  | 0, lo, xs, h, row, hlo, hhi => by
    have hrow : row = lo := by omega
    subst hrow
    simp only [checkRows, Bool.and_eq_true] at h
    rw [entrySum_eq_foldl_of_all row xs h.1]
    exact beq_iff_eq.mp h.2
  | n + 1, lo, xs, h, row, hlo, hhi => by
    simp only [checkRows, List.partition_eq_filter_filter, Bool.and_eq_true] at h
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]; omega
    by_cases hlt : row < lo + 2 ^ n
    · have hleft := checkRows_sound n lo _ h.1 row hlo hlt
      rw [← hleft]
      exact (entrySum_filter row (fun a => decide (a.1 < lo + 2 ^ n)) xs
        (fun a ha => by simp [ha, hlt])).symm
    · have hright := checkRows_sound n (lo + 2 ^ n) _ h.2 row (by omega) (by omega)
      rw [← hright]
      exact (entrySum_filter row (fun a => !decide (a.1 < lo + 2 ^ n)) xs
        (fun a ha => by simp [ha, hlt])).symm

private theorem targetCoord_eq_zero_of_ge (row : Nat) (hrow : 1024 ≤ row) :
    targetCoord row = 0 := by
  have haux : ∀ (xs : List Nat), (∀ x ∈ xs, (project x 1).1 < 1024) →
      xs.foldl (fun s x => let a := project x 1; if a.1 == row then s + a.2 else s) 0 = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      have hx : (project x 1).1 < 1024 := hxs x (by simp)
      have hne : ((project x 1).1 == row) = false := by
        cases h : ((project x 1).1 == row) with
        | false => rfl
        | true =>
          have heq := beq_iff_eq.mp h
          omega
      simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hxs y (by simp [hy]))
  apply haux
  have htarget : target.all (fun x => decide ((project x 1).1 < 1024)) = true := by
    decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp htarget x hx)

/-- Strict semantic-key order gives unique column IDs. -/
def orderedAfter (a : Term) : List Term → Bool
  | [] => true
  | b :: rest =>
    (a.p < b.p || (a.p == b.p && a.i < b.i)) && orderedAfter b rest

def ordered : List Term → Bool
  | [] => true
  | a :: rest => orderedAfter a rest

/-- Lab witness decoded from sorted projected-column IDs. -/
def witness : List Term := [
  ⟨2, 721, -12⟩, ⟨2, 723, -6⟩, ⟨2, 726, 18⟩, ⟨2, 727, -18⟩, ⟨2, 728, 18⟩,
  ⟨2, 729, 12⟩, ⟨2, 730, -18⟩, ⟨2, 731, -17⟩, ⟨2, 732, -6⟩, ⟨2, 733, 6⟩,
  ⟨2, 735, 30⟩, ⟨2, 736, -12⟩, ⟨2, 737, -6⟩, ⟨2, 738, 6⟩, ⟨2, 739, -18⟩,
  ⟨2, 740, 12⟩, ⟨2, 741, 12⟩, ⟨2, 742, -6⟩, ⟨2, 743, 6⟩, ⟨2, 746, 6⟩,
  ⟨2, 747, 12⟩, ⟨2, 748, 18⟩, ⟨2, 750, 12⟩, ⟨2, 751, 18⟩, ⟨2, 752, 12⟩,
  ⟨2, 753, -42⟩, ⟨2, 755, -24⟩, ⟨2, 757, -6⟩, ⟨2, 758, 12⟩, ⟨2, 759, -30⟩,
  ⟨2, 761, 18⟩, ⟨2, 762, -12⟩, ⟨2, 764, -6⟩, ⟨2, 765, -6⟩, ⟨2, 766, 6⟩,
  ⟨2, 767, 11⟩, ⟨2, 768, 18⟩, ⟨2, 770, -6⟩, ⟨2, 771, 18⟩, ⟨2, 772, -18⟩,
  ⟨2, 773, 6⟩, ⟨2, 775, -12⟩, ⟨2, 776, 24⟩, ⟨2, 777, 12⟩, ⟨2, 781, 24⟩,
  ⟨2, 782, -12⟩, ⟨2, 784, 18⟩, ⟨2, 786, 6⟩, ⟨2, 788, -12⟩, ⟨2, 789, 12⟩,
  ⟨2, 790, -6⟩, ⟨2, 791, -12⟩, ⟨2, 792, -30⟩, ⟨2, 795, -12⟩, ⟨2, 797, -18⟩,
  ⟨2, 798, 6⟩, ⟨2, 799, 6⟩, ⟨2, 800, -6⟩, ⟨2, 801, 6⟩, ⟨2, 803, 24⟩,
  ⟨2, 804, -18⟩, ⟨2, 805, -18⟩, ⟨2, 806, -12⟩, ⟨2, 808, -6⟩, ⟨2, 809, -12⟩,
  ⟨2, 810, -6⟩, ⟨2, 812, -23⟩, ⟨2, 813, -6⟩, ⟨2, 814, 6⟩, ⟨2, 815, 24⟩,
  ⟨2, 816, 18⟩, ⟨2, 817, 18⟩, ⟨2, 819, 6⟩, ⟨2, 820, -18⟩, ⟨2, 821, 6⟩,
  ⟨2, 823, -24⟩, ⟨2, 824, 12⟩, ⟨2, 825, -12⟩, ⟨2, 826, 6⟩, ⟨2, 827, 24⟩,
  ⟨2, 828, 24⟩, ⟨2, 829, -12⟩, ⟨2, 832, -12⟩, ⟨2, 833, -18⟩, ⟨2, 834, 6⟩,
  ⟨2, 835, -6⟩, ⟨2, 836, 24⟩, ⟨2, 837, 6⟩, ⟨2, 838, -18⟩, ⟨2, 839, -23⟩,
  ⟨2, 840, 6⟩, ⟨2, 842, 6⟩, ⟨2, 843, 6⟩, ⟨2, 844, 18⟩, ⟨2, 845, 12⟩,
  ⟨2, 846, -30⟩, ⟨2, 847, 18⟩, ⟨2, 848, -17⟩, ⟨2, 849, 24⟩, ⟨2, 850, 12⟩,
  ⟨2, 851, 7⟩, ⟨2, 852, -23⟩, ⟨2, 853, -1⟩, ⟨2, 854, 11⟩, ⟨2, 855, -12⟩,
  ⟨2, 856, -6⟩, ⟨2, 857, 11⟩, ⟨2, 858, -30⟩, ⟨2, 859, 6⟩, ⟨2, 860, 6⟩,
  ⟨2, 861, -12⟩, ⟨2, 863, 6⟩, ⟨2, 864, 12⟩, ⟨2, 865, -12⟩, ⟨2, 866, 17⟩,
  ⟨2, 867, 18⟩, ⟨2, 869, -12⟩, ⟨2, 870, 18⟩, ⟨2, 871, -18⟩, ⟨2, 872, 6⟩,
  ⟨2, 875, -6⟩, ⟨2, 876, -5⟩, ⟨2, 877, 18⟩, ⟨2, 878, -18⟩, ⟨2, 879, -12⟩,
  ⟨2, 880, 18⟩, ⟨2, 881, -12⟩, ⟨2, 882, 12⟩, ⟨2, 883, 12⟩, ⟨2, 884, -6⟩,
  ⟨2, 885, 12⟩, ⟨2, 888, -24⟩, ⟨2, 889, -6⟩, ⟨2, 890, -30⟩, ⟨2, 891, -6⟩,
  ⟨2, 892, 6⟩, ⟨2, 893, 29⟩, ⟨2, 895, -1⟩, ⟨2, 896, 24⟩, ⟨2, 898, -12⟩,
  ⟨2, 900, 6⟩, ⟨2, 901, -6⟩, ⟨2, 902, -36⟩, ⟨2, 904, -18⟩, ⟨2, 905, -6⟩,
  ⟨2, 906, -18⟩, ⟨2, 907, -12⟩, ⟨2, 908, 12⟩, ⟨2, 909, 12⟩, ⟨2, 910, 18⟩,
  ⟨2, 911, 6⟩, ⟨2, 914, 12⟩, ⟨2, 915, 12⟩, ⟨2, 916, -6⟩, ⟨2, 917, 12⟩,
  ⟨2, 918, -6⟩, ⟨2, 919, 6⟩, ⟨2, 921, 12⟩, ⟨2, 922, -18⟩, ⟨2, 923, 6⟩,
  ⟨2, 924, -42⟩, ⟨2, 925, -12⟩, ⟨2, 926, 6⟩, ⟨2, 928, -6⟩, ⟨2, 929, -12⟩,
  ⟨2, 930, 6⟩, ⟨2, 931, -12⟩, ⟨2, 932, -12⟩, ⟨2, 933, 18⟩, ⟨2, 935, 12⟩,
  ⟨2, 936, 12⟩, ⟨2, 938, -12⟩, ⟨2, 939, -42⟩, ⟨2, 942, 12⟩, ⟨2, 943, 12⟩,
  ⟨2, 944, 6⟩, ⟨2, 945, -12⟩, ⟨2, 946, 24⟩, ⟨2, 947, 6⟩, ⟨2, 949, 12⟩,
  ⟨2, 950, 18⟩, ⟨2, 951, -12⟩, ⟨2, 952, 6⟩, ⟨2, 955, -6⟩, ⟨2, 956, 12⟩,
  ⟨2, 957, 12⟩, ⟨2, 958, -12⟩, ⟨2, 959, 5⟩, ⟨2, 961, 6⟩, ⟨2, 962, 6⟩,
  ⟨2, 963, 12⟩, ⟨2, 964, -12⟩, ⟨2, 965, -24⟩, ⟨2, 966, 18⟩, ⟨2, 968, -6⟩,
  ⟨2, 969, 12⟩, ⟨2, 971, -12⟩, ⟨2, 972, 6⟩, ⟨2, 974, 17⟩, ⟨2, 975, 24⟩,
  ⟨2, 976, 12⟩, ⟨2, 977, -12⟩, ⟨2, 978, -6⟩, ⟨2, 979, 18⟩, ⟨2, 981, -6⟩,
  ⟨2, 982, 12⟩, ⟨2, 983, -6⟩, ⟨2, 985, 6⟩, ⟨2, 988, -6⟩, ⟨2, 989, 12⟩,
  ⟨2, 990, -6⟩, ⟨2, 991, -13⟩, ⟨2, 992, 6⟩, ⟨2, 994, -6⟩, ⟨2, 995, 12⟩,
  ⟨2, 996, -6⟩, ⟨2, 997, -12⟩, ⟨2, 998, -12⟩, ⟨2, 1000, -12⟩, ⟨2, 1001, -18⟩,
  ⟨2, 1002, 18⟩, ⟨2, 1004, -12⟩, ⟨2, 1006, -18⟩, ⟨2, 1007, -1⟩, ⟨2, 1008, 24⟩,
  ⟨2, 1009, -6⟩, ⟨2, 1010, 6⟩, ⟨2, 1011, -12⟩, ⟨2, 1012, 12⟩, ⟨2, 1014, 24⟩,
  ⟨2, 1015, -1⟩, ⟨2, 1016, -6⟩, ⟨2, 1018, -12⟩, ⟨2, 1019, -1⟩, ⟨2, 1020, -12⟩,
  ⟨2, 1021, -13⟩, ⟨2, 1022, 11⟩, ⟨3, 341, 4⟩, ⟨3, 380, 35⟩, ⟨3, 383, -15⟩,
  ⟨3, 384, -18⟩, ⟨3, 385, 9⟩, ⟨3, 386, 11⟩, ⟨3, 387, -18⟩, ⟨3, 388, 30⟩,
  ⟨3, 389, 12⟩, ⟨3, 390, 12⟩, ⟨3, 391, -12⟩, ⟨3, 392, -31⟩, ⟨3, 394, -2⟩,
  ⟨3, 395, 12⟩, ⟨3, 396, -41⟩, ⟨3, 397, -12⟩, ⟨3, 398, -35⟩, ⟨3, 399, -12⟩,
  ⟨3, 400, 29⟩, ⟨3, 401, -6⟩, ⟨3, 402, 34⟩, ⟨3, 403, 6⟩, ⟨3, 404, -23⟩,
  ⟨3, 405, -9⟩, ⟨3, 406, -11⟩, ⟨3, 407, 12⟩, ⟨3, 408, 41⟩, ⟨3, 409, -6⟩,
  ⟨3, 410, 18⟩, ⟨3, 412, -40⟩, ⟨3, 413, -12⟩, ⟨3, 414, 14⟩, ⟨3, 415, 12⟩,
  ⟨3, 416, -43⟩, ⟨3, 417, 6⟩, ⟨3, 418, -5⟩, ⟨3, 419, -12⟩, ⟨3, 420, -5⟩,
  ⟨3, 421, 12⟩, ⟨3, 422, 53⟩, ⟨3, 424, 23⟩, ⟨3, 425, 15⟩, ⟨3, 426, -18⟩,
  ⟨3, 427, -15⟩, ⟨3, 428, 18⟩, ⟨3, 429, 9⟩, ⟨3, 430, 6⟩, ⟨3, 434, -30⟩,
  ⟨3, 435, -24⟩, ⟨3, 436, 1⟩, ⟨3, 438, -13⟩, ⟨3, 440, -31⟩, ⟨3, 441, -6⟩,
  ⟨3, 442, -12⟩, ⟨3, 445, -15⟩, ⟨3, 446, 5⟩, ⟨3, 447, 33⟩, ⟨3, 448, -13⟩,
  ⟨3, 449, -15⟩, ⟨3, 450, 12⟩, ⟨3, 451, 36⟩, ⟨3, 452, 24⟩, ⟨3, 453, -12⟩,
  ⟨3, 454, 23⟩, ⟨3, 455, 12⟩, ⟨3, 456, 5⟩, ⟨3, 457, -12⟩, ⟨3, 458, -17⟩,
  ⟨3, 459, -6⟩, ⟨3, 460, -54⟩, ⟨3, 461, 12⟩, ⟨3, 462, -14⟩, ⟨3, 463, -24⟩,
  ⟨3, 464, 29⟩, ⟨3, 465, 33⟩, ⟨3, 466, 1⟩, ⟨3, 467, -9⟩, ⟨3, 468, 24⟩,
  ⟨3, 469, 21⟩, ⟨3, 470, 35⟩, ⟨3, 471, 8⟩, ⟨3, 472, 18⟩, ⟨3, 473, -9⟩,
  ⟨3, 474, -35⟩, ⟨3, 475, -18⟩, ⟨3, 476, 8⟩, ⟨3, 477, 12⟩, ⟨3, 478, -48⟩,
  ⟨3, 479, 6⟩, ⟨3, 480, -23⟩, ⟨3, 482, 6⟩, ⟨3, 484, 31⟩, ⟨3, 485, -18⟩,
  ⟨3, 486, -24⟩, ⟨3, 487, 33⟩, ⟨3, 488, 24⟩, ⟨3, 489, -21⟩, ⟨3, 490, 23⟩,
  ⟨3, 491, 33⟩, ⟨3, 493, -33⟩, ⟨3, 494, -12⟩, ⟨3, 495, 12⟩, ⟨3, 496, 29⟩,
  ⟨3, 498, 30⟩, ⟨3, 500, -42⟩, ⟨3, 501, -6⟩, ⟨3, 502, 7⟩, ⟨3, 503, -18⟩,
  ⟨3, 504, -19⟩, ⟨3, 505, 18⟩, ⟨3, 506, 6⟩, ⟨3, 507, -16⟩, ⟨3, 508, -18⟩,
  ⟨3, 509, 21⟩, ⟨3, 510, 16⟩, ⟨3, 511, -22⟩, ⟨3, 512, 18⟩, ⟨3, 513, 22⟩,
  ⟨3, 515, -27⟩, ⟨3, 516, -12⟩, ⟨3, 517, 21⟩, ⟨3, 518, 4⟩, ⟨3, 519, -6⟩,
  ⟨3, 520, 13⟩, ⟨3, 522, -59⟩, ⟨3, 524, 12⟩, ⟨3, 525, -35⟩, ⟨3, 526, -14⟩,
  ⟨3, 527, 12⟩, ⟨3, 528, 37⟩, ⟨3, 529, -27⟩, ⟨3, 530, -5⟩, ⟨3, 531, 15⟩,
  ⟨3, 532, 41⟩, ⟨3, 533, -21⟩, ⟨3, 534, 47⟩, ⟨3, 535, 21⟩, ⟨3, 536, -11⟩,
  ⟨3, 537, -9⟩, ⟨3, 538, 8⟩, ⟨3, 539, 24⟩, ⟨3, 540, -1⟩, ⟨3, 541, -18⟩,
  ⟨3, 542, 1⟩, ⟨3, 543, 6⟩, ⟨3, 544, -53⟩, ⟨3, 546, 13⟩, ⟨3, 548, -1⟩,
  ⟨3, 549, 57⟩, ⟨3, 550, -18⟩, ⟨3, 551, -33⟩, ⟨3, 552, -29⟩, ⟨3, 553, 33⟩,
  ⟨3, 554, 12⟩, ⟨3, 555, -45⟩, ⟨3, 556, 23⟩, ⟨3, 557, 33⟩, ⟨3, 558, -13⟩,
  ⟨3, 559, -33⟩, ⟨3, 560, 7⟩, ⟨3, 561, 39⟩, ⟨3, 562, -7⟩, ⟨3, 564, 13⟩,
  ⟨3, 566, -48⟩, ⟨3, 567, -12⟩, ⟨3, 568, 7⟩, ⟨3, 569, -33⟩, ⟨3, 570, -31⟩,
  ⟨3, 571, 33⟩, ⟨3, 572, 12⟩, ⟨3, 573, -45⟩, ⟨3, 574, 12⟩, ⟨3, 575, 33⟩,
  ⟨3, 576, 6⟩, ⟨3, 577, -33⟩, ⟨3, 578, 16⟩, ⟨3, 579, 33⟩, ⟨3, 580, -2⟩,
  ⟨3, 581, -15⟩, ⟨3, 582, -17⟩, ⟨3, 583, 15⟩, ⟨3, 584, -19⟩, ⟨3, 585, -6⟩,
  ⟨3, 586, 42⟩, ⟨3, 587, -6⟩, ⟨3, 588, -1⟩, ⟨3, 589, 21⟩, ⟨3, 590, -16⟩,
  ⟨3, 591, -9⟩, ⟨3, 592, -24⟩, ⟨3, 593, 33⟩, ⟨3, 594, 29⟩, ⟨3, 595, -33⟩,
  ⟨3, 596, 18⟩, ⟨3, 597, 45⟩, ⟨3, 598, 1⟩, ⟨3, 599, -33⟩, ⟨3, 600, 31⟩,
  ⟨3, 601, 33⟩, ⟨3, 602, -37⟩, ⟨3, 603, -15⟩, ⟨3, 604, 7⟩, ⟨3, 605, 6⟩,
  ⟨3, 606, -6⟩, ⟨3, 607, -6⟩, ⟨3, 608, 31⟩, ⟨3, 609, -24⟩, ⟨3, 610, -30⟩,
  ⟨3, 611, 15⟩, ⟨3, 612, 7⟩, ⟨3, 613, -15⟩, ⟨3, 614, -1⟩, ⟨3, 615, 33⟩,
  ⟨3, 616, 19⟩, ⟨3, 617, -33⟩, ⟨3, 619, 33⟩, ⟨3, 620, 12⟩, ⟨3, 621, -27⟩,
  ⟨3, 622, 24⟩, ⟨3, 623, 33⟩, ⟨3, 624, -7⟩, ⟨3, 625, -33⟩, ⟨3, 626, 13⟩,
  ⟨3, 627, -9⟩, ⟨3, 628, -19⟩, ⟨3, 630, 19⟩, ⟨3, 631, -15⟩, ⟨3, 632, -54⟩,
  ⟨3, 633, 4⟩, ⟨3, 634, -6⟩, ⟨3, 635, -33⟩, ⟨3, 636, 5⟩, ⟨3, 637, 27⟩,
  ⟨3, 638, -12⟩, ⟨3, 639, -45⟩, ⟨3, 640, 5⟩, ⟨3, 641, 33⟩, ⟨3, 642, 16⟩,
  ⟨3, 643, -33⟩, ⟨3, 644, 6⟩, ⟨3, 645, 21⟩, ⟨3, 646, -54⟩, ⟨3, 647, -15⟩,
  ⟨3, 648, 6⟩, ⟨3, 649, 18⟩, ⟨3, 650, 4⟩, ⟨3, 651, -18⟩, ⟨3, 652, 14⟩,
  ⟨3, 653, -9⟩, ⟨3, 654, -53⟩, ⟨3, 655, 21⟩, ⟨3, 656, 42⟩, ⟨3, 657, -21⟩,
  ⟨3, 658, 5⟩, ⟨3, 659, 45⟩, ⟨3, 660, 8⟩, ⟨3, 661, -45⟩, ⟨3, 662, 8⟩,
  ⟨3, 663, 45⟩, ⟨3, 664, -7⟩, ⟨3, 665, -15⟩, ⟨3, 666, 24⟩, ⟨3, 667, 21⟩,
  ⟨3, 668, -24⟩, ⟨3, 669, -21⟩, ⟨3, 670, 25⟩, ⟨3, 671, -15⟩, ⟨3, 672, -13⟩,
  ⟨3, 673, 15⟩, ⟨3, 674, 25⟩, ⟨3, 675, -15⟩, ⟨3, 676, -30⟩, ⟨3, 677, 33⟩,
  ⟨3, 678, -5⟩, ⟨3, 679, -33⟩, ⟨3, 680, 5⟩, ⟨3, 681, 33⟩, ⟨11, 96, 1⟩,
  ⟨11, 97, -12⟩, ⟨11, 98, -37⟩, ⟨11, 99, 6⟩, ⟨11, 100, -22⟩, ⟨11, 101, -21⟩,
  ⟨11, 102, 11⟩, ⟨11, 103, 21⟩, ⟨11, 104, 9⟩, ⟨11, 105, -18⟩, ⟨11, 106, 2⟩,
  ⟨11, 107, 6⟩, ⟨11, 108, 53⟩, ⟨11, 109, -12⟩, ⟨11, 110, 10⟩, ⟨11, 111, 6⟩,
  ⟨11, 112, -29⟩, ⟨11, 113, -3⟩, ⟨11, 114, 24⟩, ⟨11, 115, -12⟩, ⟨11, 116, -8⟩,
  ⟨11, 117, 21⟩, ⟨11, 118, 2⟩, ⟨11, 119, -21⟩, ⟨11, 120, -29⟩, ⟨11, 121, 21⟩,
  ⟨11, 122, -1⟩, ⟨11, 123, -39⟩, ⟨11, 125, 12⟩, ⟨11, 126, -5⟩, ⟨11, 127, -12⟩,
  ⟨11, 128, 11⟩, ⟨11, 129, 39⟩, ⟨11, 130, -5⟩, ⟨11, 131, -3⟩, ⟨11, 132, -12⟩,
  ⟨11, 133, 3⟩, ⟨11, 134, -2⟩, ⟨11, 135, -12⟩, ⟨11, 136, 14⟩, ⟨11, 137, -9⟩,
  ⟨11, 138, -23⟩, ⟨11, 139, 9⟩, ⟨11, 140, -1⟩, ⟨11, 141, 6⟩, ⟨11, 142, -23⟩,
  ⟨11, 143, 24⟩, ⟨11, 144, 8⟩, ⟨11, 145, -24⟩, ⟨11, 146, 6⟩, ⟨11, 147, 6⟩,
  ⟨11, 148, 1⟩, ⟨11, 149, -9⟩, ⟨11, 150, 66⟩, ⟨11, 151, 9⟩, ⟨11, 152, -25⟩,
  ⟨11, 153, 12⟩, ⟨11, 154, -3⟩, ⟨11, 156, 10⟩, ⟨11, 157, 3⟩, ⟨11, 158, 10⟩,
  ⟨11, 159, 6⟩, ⟨11, 160, -40⟩, ⟨11, 161, 12⟩, ⟨11, 162, -5⟩, ⟨11, 163, -12⟩,
  ⟨11, 164, 21⟩, ⟨11, 165, 6⟩, ⟨11, 166, -12⟩, ⟨11, 167, -21⟩, ⟨11, 168, 30⟩,
  ⟨11, 169, 21⟩, ⟨11, 170, 4⟩, ⟨11, 171, -6⟩, ⟨11, 172, 7⟩, ⟨11, 173, 12⟩,
  ⟨11, 174, -12⟩, ⟨11, 175, -12⟩, ⟨11, 176, 5⟩, ⟨11, 177, -51⟩, ⟨11, 178, -11⟩,
  ⟨11, 179, 12⟩, ⟨11, 181, -12⟩, ⟨11, 182, -2⟩, ⟨11, 183, 39⟩, ⟨11, 184, 2⟩,
  ⟨11, 185, -21⟩, ⟨31, 34, 11⟩, ⟨31, 35, -12⟩, ⟨31, 36, -13⟩, ⟨31, 37, 12⟩,
  ⟨31, 38, 25⟩, ⟨31, 39, -6⟩, ⟨31, 40, 16⟩, ⟨31, 41, 21⟩, ⟨31, 42, 13⟩,
  ⟨31, 43, -21⟩, ⟨31, 44, 3⟩, ⟨31, 45, 6⟩, ⟨31, 46, 4⟩, ⟨31, 47, -12⟩,
  ⟨31, 48, -29⟩, ⟨31, 49, 12⟩, ⟨31, 50, -28⟩, ⟨31, 51, -6⟩, ⟨31, 52, 17⟩,
  ⟨31, 53, 3⟩, ⟨31, 54, -6⟩, ⟨31, 55, -6⟩, ⟨31, 56, -4⟩, ⟨31, 57, -21⟩,
  ⟨31, 58, -14⟩, ⟨31, 59, 9⟩, ⟨31, 60, 23⟩, ⟨31, 61, -9⟩, ⟨31, 62, -5⟩,
  ⟨31, 63, 39⟩, ⟨31, 64, 17⟩, ⟨31, 65, -24⟩]

theorem witness_shape :
    (witness.length == 633 && ordered witness &&
      witness.all (fun t => t.coeff.natAbs ≤ 66) &&
      witness.any (fun t => t.coeff.natAbs == 66)) = true := by decide +kernel

theorem multiplier_one : identity witness = true := by decide +kernel

/-- Exact integer matrix identity `(A x)_row = b_row` for every row `row : Nat`. -/
theorem multiplier_one_exact : ∀ row : Nat, rowSum witness row = targetCoord row := by
  intro row
  have hchk : checkRows 10 0 (entries witness) = true :=
    (Bool.and_eq_true _ _ |>.mp multiplier_one).2
  by_cases hlt : row < 1024
  · exact checkRows_sound 10 0 (entries witness) hchk row (Nat.zero_le row) (by omega)
  · have hge : 1024 ≤ row := by omega
    rw [targetCoord_eq_zero_of_ge row hge]
    apply entrySum_eq_zero_of_forall_ne
    intro a ha
    have hb := checkRows_bounds 10 0 (entries witness) hchk a ha
    omega

end KleinE2046

#print axioms KleinE2046.factorization
#print axioms KleinE2046.factors_prime
#print axioms KleinE2046.phi2046
#print axioms KleinE2046.phi1023
#print axioms KleinE2046.target_nodup
#print axioms KleinE2046.common_orbit_len
#print axioms KleinE2046.common_orbit
#print axioms KleinE2046.target_hodge
#print axioms KleinE2046.witness_shape
#print axioms KleinE2046.checkRows_bounds
#print axioms KleinE2046.checkRows_sound
#print axioms KleinE2046.multiplier_one
#print axioms KleinE2046.multiplier_one_exact
