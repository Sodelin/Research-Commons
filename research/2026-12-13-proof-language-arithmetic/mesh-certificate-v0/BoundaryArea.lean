import Init
import Init.Omega
set_option autoImplicit false
namespace BoundaryArea

abbrev Pt := Int × Int
def sub (x y : Pt) : Pt := (x.1-y.1,x.2-y.2)
def det (x y : Pt) := x.1*y.2-x.2*y.1
def dot (x y : Pt) := x.1*y.1+x.2*y.2
def leftNormal (x : Pt) : Pt := (-x.2,x.1)
def sq (x : Int) := x*x
def norm2 (x : Pt) := sq x.1 + sq x.2
def fan (p x y : Pt) := det (sub x p) (sub y p)
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n+f n
def twiceSigned (x : Nat → Pt) (n : Nat) := total (fun i => det (x i) (x (i+1))) n

-- Signed support is measured on the left of each oriented edge.
theorem physical (p x y : Pt) :
    let v := sub y x
    let w := leftNormal v
    dot w v = 0 ∧ norm2 w = norm2 v ∧ dot w (sub p x) = fan p x y := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>
    simp only [fan,det,norm2,sq,dot,leftNormal,sub,Int.sub_mul,Int.mul_sub,
      Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_comm] <;> omega

theorem translate (p x y : Pt) :
    fan p x y=det x y+det p x-det p y := by
  simp only [fan,det,sub,Int.mul_sub,Int.sub_mul,Int.mul_comm]; omega

-- The endpoint term is necessary on an open chain.
theorem chain (x : Nat → Pt) (p : Pt) (n : Nat) :
    total (fun i => fan p (x i) (x (i+1))) n =
      twiceSigned x n+det p (x 0)-det p (x n) := by
  unfold twiceSigned
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,translate]; omega

theorem cancel (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0) :
    total (fun i => fan p (x i) (x (i+1))) n = twiceSigned x n := by
  rw [chain,closed]; omega

-- Exact correction ledger for arbitrary signs, arbitrary comparison lengths.
theorem defect (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0)
    (F r : Int) (L : Nat → Int) :
    F*twiceSigned x n - r*total L n =
      total (fun i => F*fan p (x i) (x (i+1))-r*L i) n := by
  rw [←cancel x p n closed]
  clear closed
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,Int.mul_add]
    omega

theorem sq_mono {x y : Int} (hx : 0≤x) (hy : 0≤y) : sq x≤sq y ↔ x≤y := by
  unfold sq
  constructor
  · intro h
    apply Int.le_of_not_gt
    intro e
    have l := Int.mul_lt_mul_of_pos_left e (Int.lt_of_le_of_lt hy e)
    have u := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt e) hy
    omega
  · intro h
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h hx)
      (Int.mul_le_mul_of_nonneg_left h hy)

theorem sqprod (a b : Int) : sq (a*b) = sq a*sq b := by
  simp only [sq,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

-- L/Q and U/Q enclose edge length, c/S and d/S enclose left signed
-- support. All conditions are finite squared inequalities and sign tests.
structure Bounds (p x y : Pt) (Q S c d L U : Int) : Prop where
  nonneg : 0≤fan p x y
  lo : 0≤L
  hi : 0≤U
  lenLo : sq L ≤ sq Q*norm2 (sub y x)
  lenHi : sq Q*norm2 (sub y x) ≤ sq U
  suppLo : sq c*norm2 (sub y x) ≤ sq (S*fan p x y)
  suppHi : sq (S*fan p x y) ≤ sq d*norm2 (sub y x)

theorem local_band {p x y : Pt} {Q S c d L U : Int}
    (hq : 0<Q) (hs : 0<S) (hc : 0≤c) (hd : 0≤d)
    (h : Bounds p x y Q S c d L U) :
    c*L ≤ Q*S*fan p x y ∧ Q*S*fan p x y ≤ d*U := by
  have nn := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hq hs)) h.nonneg
  have qq : 0≤sq Q := Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq)
  constructor
  · apply (sq_mono (Int.mul_nonneg hc h.lo) nn).mp
    have t := Int.mul_le_mul_of_nonneg_left h.lenLo (show 0≤sq c from Int.mul_nonneg hc hc)
    have w := Int.mul_le_mul_of_nonneg_left h.suppLo qq
    rw [Int.mul_left_comm] at t
    rw [Int.mul_assoc Q S, sqprod c, sqprod Q]
    exact Int.le_trans t w
  · apply (sq_mono nn (Int.mul_nonneg hd h.hi)).mp
    have t := Int.mul_le_mul_of_nonneg_left h.lenHi (show 0≤sq d from Int.mul_nonneg hd hd)
    have w := Int.mul_le_mul_of_nonneg_left h.suppHi qq
    rw [Int.mul_left_comm] at t
    rw [Int.mul_assoc Q S, sqprod d, sqprod Q]
    exact Int.le_trans w t

theorem enclose (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0)
    (Q S c d : Int) (hq : 0<Q) (hs : 0<S) (hc : 0≤c) (hd : 0≤d)
    (L U : Nat → Int)
    (h : ∀ i, i<n → Bounds p (x i) (x (i+1)) Q S c d (L i) (U i)) :
    c*total L n ≤ Q*S*twiceSigned x n ∧ Q*S*twiceSigned x n ≤ d*total U n := by
  rw [←cancel x p n closed]
  clear closed
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := local_band hq hs hc hd (h n (by omega))
    simp only [total,Int.mul_add]
    exact ⟨Int.add_le_add a.1 b.1,Int.add_le_add a.2 b.2⟩

theorem tangential (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0)
    (Q S r : Int) (hq : 0<Q) (hs : 0<S) (hr : 0≤r)
    (L : Nat → Int)
    (h : ∀ i, i<n → Bounds p (x i) (x (i+1)) Q S r r (L i) (L i)) :
    Q*S*twiceSigned x n = r*total L n := by
  have := enclose x p n closed Q S r r hq hs hr hr L L h
  omega

-- D/S is any proposed diameter, not assumed to be a farthest-point
-- distance. This exact criterion also allows cancellation of opposite errors.
theorem quarter_criterion (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0)
    (Q S D : Int) (L : Nat → Int) :
    (2*Q*S*twiceSigned x n = D*total L n) ↔
      total (fun i => 2*Q*S*fan p (x i) (x (i+1))-D*L i) n = 0 := by
  rw [←defect x p n closed]; constructor <;> intro h <;> omega

theorem support_error (x : Nat → Pt) (p : Pt) (n : Nat) (closed : x n=x 0)
    (Q S r e : Int) (hq : 0<Q) (hs : 0<S) (he : 0≤e) (hr : e≤r)
    (L : Nat → Int)
    (h : ∀ i, i<n → Bounds p (x i) (x (i+1)) Q S (r-e) (r+e) (L i) (L i)) :
    let err := Q*S*twiceSigned x n-r*total L n;
    -(e*total L n) ≤ err ∧ err ≤ e*total L n := by
  have t := enclose x p n closed Q S (r-e) (r+e) hq hs (by omega) (by omega) L L h
  rw [Int.sub_mul, Int.add_mul] at t
  dsimp only
  constructor <;> omega

#print axioms quarter_criterion
#print axioms support_error
#print axioms physical
#print axioms chain
#print axioms defect
#print axioms enclose
#print axioms tangential
end BoundaryArea
