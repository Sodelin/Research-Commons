import RepresentedUnitPower
import CubicCellBudget
set_option autoImplicit false
namespace FinitePowerSecant
open ModulusZone (Value)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same same_trans delta)
open WindowSlope (le area)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open UnitPowerModulus (power ipow_pos ipow_prod ipow_mono diff_upper)
variable {p q r D : Int}

private theorem nonneg_scale {a x y : Int} (ha : 0≤a) (p : x≤y) : a*x≤a*y := by
  by_cases h : 0<a
  · exact scale h p
  rw [anti (order h) ha,zeroTimes,zeroTimes]
  exact refl _

private theorem right_mono {a x y : Int} (ha : 0≤a) (p : x≤y) : x*a≤y*a := by
  rw [timesComm x a,timesComm y a]
  exact nonneg_scale ha p

private theorem pow_nonneg {d : Int} (p : 0≤d) (n : Nat) : 0≤d^n := by
  induction n with
  | zero => exact weak (positive 0)
  | succ n r =>
    rw [Int.pow_succ]
    have h := right_mono p r
    rwa [zeroTimes] at h

def geom (p q : Int) : Nat → Int
  | 0 => 1
  | n+1 => geom p q n*q+p^(n+1)

theorem factor (p q : Int) (n : Nat) :
    (q-p)*geom p q n = q^(n+1)-p^(n+1) := by
  induction n with
  | zero =>
    rw [Int.pow_succ q,Int.pow_succ p,Int.pow_zero,Int.pow_zero,Int.one_mul,Int.one_mul]
    change (q-p)*1=q-p
    rw [timesComm _ 1,Int.one_mul]
  | succ n h =>
    rw [geom,distribute,←slide,h,Int.pow_succ q (n+1),Int.pow_succ p (n+1)]
    rw [subTimes,timesComm (q-p) (p^(n+1)),timesSub,comm (q^(n+1)*q-p^(n+1)*q)]
    exact close _ _ _

theorem diagonal_raw (p : Int) (n : Nat) :
    geom p p n = Int.ofNat (n+1)*p^n := by
  induction n with
  | zero =>
    change 1=1*p^0
    rw [Int.pow_zero,Int.one_mul]
  | succ n h =>
    rw [geom,h,slide,←Int.pow_succ,show Int.ofNat (n+1+1)=Int.ofNat (n+1)+1 from rfl,
      distributeLeft,Int.one_mul]

theorem homogeneous (p q k : Int) (n : Nat) :
    geom (p*k) (q*k) n = geom p q n*k^n := by
  induction n with
  | zero => change 1=1*k^0; rw [Int.pow_zero,Int.one_mul]
  | succ n h =>
    rw [geom,geom,h,←ipow_prod p k,Int.pow_succ k n,distributeLeft]
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]

theorem raw_endpoints (n : Nat) (a : 0≤p) (h : p≤q) :
    Int.ofNat (n+1)*p^n≤geom p q n ∧ geom p q n≤Int.ofNat (n+1)*q^n := by
  have q0 := tri a h
  induction n with
  | zero =>
    change 1*p^0≤1 ∧ 1≤1*q^0
    rw [Int.pow_zero,Int.pow_zero,Int.one_mul]
    exact ⟨refl _,refl _⟩
  | succ n ih =>
    have scaleN : 0≤Int.ofNat (n+1)*p^n := by
      have E := nonneg_scale (weak (positive n)) (pow_nonneg a n)
      rwa [timesComm (Int.ofNat (n+1)) 0,zeroTimes] at E
    have l := tri (nonneg_scale scaleN h) (right_mono q0 ih.1)
    have r := right_mono q0 ih.2
    have L := orderJoin l (refl (p^(n+1)))
    have R := orderJoin r (ipow_mono a h (n+1))
    have E (a : Int) : Int.ofNat (n+1+1)*a^(n+1)=Int.ofNat (n+1)*a^n*a+a^(n+1) := by
      rw [show Int.ofNat (n+1+1)=Int.ofNat (n+1)+1 from rfl,distributeLeft,Int.one_mul,slide,←Int.pow_succ]
    rw [E p,E q,geom]
    exact ⟨L,R⟩

/-- Exact common-stock bound on slope error. The diameter bound in
    the next proof is independent of any derivative function selector. -/
theorem raw_error (n : Nat) (p0 : 0≤p) (pr : p≤r) (rq : r≤q) (qD : q≤D) :
    let E := Int.ofNat (n+2)*Int.ofNat (n+1)*(D^n*(q-p));
    -E≤geom p q (n+1)-Int.ofNat (n+2)*r^(n+1) ∧
    geom p q (n+1)-Int.ofNat (n+2)*r^(n+1)≤E := by
  have pq := tri pr rq
  have m := positive (n+1)
  have R1 := scale m (ipow_mono p0 pr (n+1))
  have R2 := scale m (ipow_mono (tri p0 pr) rq (n+1))
  obtain ⟨l,u⟩ := raw_endpoints (n+1) p0 pq
  have C := scale m (diff_upper n p0 pq qD)
  rw [timesSub,←slide] at C
  have b := orderJoin u (negOrder R1)
  have a := orderJoin l (negOrder R2)
  change -_≤_ ∧ _≤_
  rw [←Int.sub_eq_add_neg] at b a
  exact ⟨tri (by
    have q := negOrder C
    rw [diff] at q
    exact q) a,tri b C⟩

def secant (n : Nat) (x y : Value) : Value :=
  ⟨geom (x.v*y.d) (y.v*x.d) n,(x.d*y.d)^n,ipow_pos (mulPos x.pos y.pos) n⟩

def derivative (n : Nat) (t : Value) : Value := mul (atom (Int.ofNat (n+1))) (power n t)

theorem exact_increment (n : Nat) (x y : Value) :
    Same (area x y (secant n x y)) (add (power (n+1) y) (neg (power (n+1) x))) := by
  dsimp only [Same,secant,area,delta,add,power,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-_),timesNeg,timesComm (y.d^(n+1)) (x.v^(n+1)),←Int.sub_eq_add_neg,
    ipow_prod y.v x.d,ipow_prod x.v y.d,
    factor (x.v*y.d) (y.v*x.d) n,ipow_prod y.d x.d,timesComm y.d x.d,
    Int.pow_succ (x.d*y.d) n,timesComm ((x.d*y.d)^n) (x.d*y.d)]

theorem diagonal (n : Nat) (x : Value) : Same (secant n x x) (derivative n x) := by
  dsimp only [Same,secant,derivative,mul,atom,power]
  rw [diagonal_raw,←ipow_prod x.v x.d,←ipow_prod x.d x.d,Int.one_mul,
    slide,slide,slide,timesComm (x.d^n)]

#print axioms factor
#print axioms diagonal_raw
#print axioms homogeneous
#print axioms raw_endpoints
#print axioms raw_error
#print axioms exact_increment
#print axioms diagonal
end FinitePowerSecant
