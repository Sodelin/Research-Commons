import PolynomialChartScan1730
set_option autoImplicit false
namespace PolynomialZeroOrder
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open EndpointMotion (add)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open Spike.Stack (both transV assoc symV)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd carryLe carrySep)
open UnitPowerModulus (power ipow_pos ipow_mono)
open PolynomialWidth (Term eval)
open NonnegativePolynomialChart (z o Nonnegative Inv)

def LeastBound (e : Nat) (A : Value) (l : List Term) : Prop :=
  (0<A.v → e≤1) ∧ ∀ p, p ∈ l → 0<p.coeff.v → e≤p.offset+2

def major (A : Value) : List Term → Int
| [] => FiniteScalarModulus.major A
| p::ps => FiniteScalarModulus.major p.coeff + major A ps

private theorem mt (a b : Value) : mul a b=mul b a := by
  dsimp only [mul]; congr 1 <;> exact timesComm _ _

private theorem neutral (x : Value) : add x z=x := by
  rw [symV x z,Spike.Stack.ze]

private theorem zprod (x c : Value) (q : c.v=0) : Same (mul x c) z := by
  dsimp only [Same,mul,z,atom]
  rw [q,timesComm x.v 0,zeroTimes,zeroTimes,zeroTimes]

private theorem zprod_left (x c : Value) (q : x.v=0) : Same (mul x c) z := by
  rw [mt]
  exact zprod c x q

private theorem weak_m {c x y : Value} (p : 0≤c.v) (h : le x y) :
    le (mul x c) (mul y c) := by
  by_cases q : 0<c.v
  · have T := scale (mulPos q c.pos) h
    dsimp only [le,mul] at T ⊢
    simp only [slide,timesComm,switch] at T ⊢
    exact T
  exact carryLe (zprod _ _ (anti (order q) p)).symm
    (zprod _ _ (anti (order q) p)).symm (refl _)

private theorem coord_lo {x : Value} (h : le z x) : 0≤x.v := by
  change 0*x.d≤x.v*1 at h
  rwa [zeroTimes,timesComm x.v 1,Int.one_mul] at h
private theorem coord_hi {x : Value} (h : le x o) : x.v≤x.d := by
  change x.v*1≤1*x.d at h
  rwa [timesComm x.v 1,Int.one_mul,Int.one_mul] at h

private theorem pow_sum (x : Int) (e n : Nat) : x^(e+n)=x^e*x^n := by
  induction n with
  | zero => rw [Nat.add_zero,Int.pow_zero,timesComm _ 1,Int.one_mul]
  | succ n ih => rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ,slide]

private theorem pow_nonnegative {a : Int} (h : 0≤a) (e : Nat) : 0≤a^e := by
  cases e with
  | zero => exact weak (positive 0)
  | succ n =>
    have Z : (0:Int)^(n+1)=0 := by rw [Int.pow_succ,timesComm _ 0,zeroTimes]
    exact Z ▸ (ipow_mono (show (0:Int)≤0 from refl _) h (n+1))

private theorem weak_int {a b c : Int} (h : 0≤a) (p : b≤c) : a*b≤a*c := by
  by_cases q : 0<a
  · exact scale q p
  rw [anti (order q) h,zeroTimes,zeroTimes]
  exact refl _

theorem power_drop {x : Value} (a : le z x) (b : le x o) {e n : Nat} (h : e≤n) :
    le (power n x) (power e x) := by
  have split {i j : Nat} (h : i≤j) : ∃ d, j=i+d := by
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨m,rfl⟩ := ih
      exact ⟨m+1,rfl⟩
  obtain ⟨m,rfl⟩ := split h
  have p := ipow_mono (coord_lo a) (coord_hi b) m
  have F := weak_int (pow_nonnegative (coord_lo a) e) p
  have R := rightScale (ipow_pos x.pos e) F
  dsimp only [le,power]
  rw [pow_sum x.v,pow_sum x.d]
  conv at R => lhs; simp only [slide,timesComm,switch]
  conv at R => rhs; simp only [slide,timesComm,switch]
  conv => lhs; simp only [slide,timesComm,switch]
  conv => rhs; simp only [slide,timesComm,switch]
  exact R

private theorem unit (x : Value) : Same (power 1 x) x := by
  dsimp only [Same,power]
  rw [Int.pow_succ x.v,Int.pow_succ x.d,Int.pow_zero,Int.pow_zero,Int.one_mul,Int.one_mul]

private theorem pow_starts (n : Nat) : (power (n+1) z).v=0 := by
  dsimp only [power,z,atom]
  rw [Int.pow_succ,timesComm _ 0,zeroTimes]

theorem at_zero (C A : Value) (l : List Term) : Same (eval C A l z) C := by
  induction l with
  | nil =>
    exact same_trans (carryAdd (zprod_left z A rfl) rfl) (show Same (add z C) C from by rw [Spike.Stack.ze]; rfl)
  | cons p ps ih =>
    change Same (add (mul (power (p.offset+2) z) p.coeff) (eval C A ps z)) C
    exact same_trans (carryAdd (zprod_left _ _ (pow_starts (p.offset+1))) ih)
      (show Same (add z C) C from by rw [Spike.Stack.ze];rfl)

theorem shift (C A : Value) (l : List Term) (x : Value) :
    Same (eval C A l x) (add (eval z A l x) C) := by
  induction l with
  | nil =>
    change Same (add (mul x A) C) (add (add (mul x A) z) C)
    rw [neutral];rfl
  | cons p ps ih =>
    change Same (add (mul (power (p.offset+2) x) p.coeff) (eval C A ps x))
      (add (add (mul (power (p.offset+2) x) p.coeff) (eval z A ps x)) C)
    rw [assoc]
    exact carryAdd rfl ih

private theorem cap_add (p q : Int) (u : Value) :
    Same (add (mul u (atom p)) (mul u (atom q))) (mul u (atom (p+q))) := by
  dsimp only [Same,add,mul,atom, AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,timesComm,switch,Int.one_mul] <;> exact refl _

private theorem term_bound {x c : Value} (a : le z x) (b : le x o) (hc : 0≤c.v) {e n : Nat}
    (d : 0<c.v→e≤n) :
    le (mul (power n x) c) (mul (power e x) (atom (FiniteScalarModulus.major c))) := by
  by_cases p : 0<c.v
  · have H := power_drop a b (d p)
    apply transV (weak_m hc H)
    rw [mt (power e x) c,mt (power e x) (atom _)]
    exact weak_m (pow_nonnegative (coord_lo a) e) (FiniteScalarModulus.major_bounds c).2.2
  have E := zprod (power n x) c (anti (order p) hc)
  have Q := mulPos (FiniteScalarModulus.major_bounds c).1 (show (0:Int)<1 from positive 0)
  have J : 0≤(mul (power e x) (atom (FiniteScalarModulus.major c))).v := by
    change 0≤x.v^e*FiniteScalarModulus.major c
    have R := weak_int (pow_nonnegative (coord_lo a) e) (weak (FiniteScalarModulus.major_bounds c).1)
    rwa [timesComm _ 0,zeroTimes] at R
  apply carryLe E.symm rfl
  change 0 * _≤ _ * 1
  rwa [zeroTimes,timesComm _ 1,Int.one_mul]

theorem upper {A x : Value} (l : List Term) {e : Nat} (a : le z x) (b : le x o)
    (hA : 0≤A.v) (h : Nonnegative l) (m : LeastBound e A l) :
    le (eval z A l x) (mul (power e x) (atom (major A l))) := by
  induction l with
  | nil =>
    change le (add (mul x A) z) (mul (power e x) (atom (FiniteScalarModulus.major A)))
    rw [neutral]
    exact carryLe (CubicTiltFTC.prod (unit x) rfl) rfl (term_bound a b hA m.1)
  | cons p ps ih =>
    change le (add (mul (power (p.offset+2) x) p.coeff) (eval z A ps x))
      (mul (power e x) (atom (FiniteScalarModulus.major p.coeff + major A ps)))
    have E := term_bound a b (h p (.head ps)) (m.2 p (.head ps))
    have F := ih (fun r q=>h r (.tail p q)) ⟨m.1,fun r q=>m.2 r (.tail p q)⟩
    exact carryLe rfl (cap_add _ _ _) (both E F)

private theorem ones (n : Nat) : (1:Int)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,ih,Int.one_mul]

/-- Growth at the actual rational point 1/j yields a necessary lower
    inverse precision, without an unspecified real limit or sampler. -/
theorem inverse_floor (C A : Value) (l : List Term) {e : Nat} (hA : 0≤A.v)
    (h : Nonnegative l) (m : LeastBound e A l) {j k : Int} (hj : 0<j) (hk : 0<k)
    (J : Inv (eval C A l) j k) : j^e≤ k*major A l := by
  let X : Value := ⟨1,j,hj⟩
  have a : le z X := by
    change 0*j≤1*1
    rw [zeroTimes,Int.one_mul]
    exact weak (positive 0)
  have b : le X o := by
    change 1*1≤1*j
    rw [Int.one_mul,Int.one_mul]
    exact hj
  have s : Sep j z X := by
    change 1*j≤j*(1*1-0*j)
    rw [zeroTimes,Int.one_mul,Int.one_mul,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm j 1,Int.one_mul]
    exact refl _
  have r := J z X (refl _) b s
  have r' : Sep k (add z C) (add (eval z A l X) C) :=
    carrySep (same_trans (at_zero C A l) (show Same C (add z C) from by rw [Spike.Stack.ze];rfl))
      (shift C A l X) r
  have w := CutMesh.right hk (upper l a b hA h m) ((FamilyFTC.shiftSep _ _ _ _).mp r')
  change 1*(j^e*1)≤k*((1^e*major A l)*1-0*(j^e*1)) at w
  rwa [Int.one_mul,ones,Int.one_mul,timesComm (j^e) 1,Int.one_mul,
    timesComm (major A l) 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero] at w

#print axioms shift
#print axioms Int.sub_eq_add_neg
#print axioms FamilyFTC.shiftSep
#print axioms CutMesh.right
#print axioms inverse_floor
#print axioms pow_sum
#print axioms pow_nonnegative
#print axioms at_zero
#print axioms power_drop
#print axioms upper
end PolynomialZeroOrder

