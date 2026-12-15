import SignedSquareFTC1825
import BoundedPolynomialChart1750
set_option autoImplicit false
namespace OscillatingCubicFTC
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open PolynomialWidth (Term eval sec deriv)
open FiniteScalarModulus (major major_bounds)
open FiniteIntervalBounds (Bounded)
open FinitePowerSecant (secant derivative)
open NamedGraph (Agree constant)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open CompletedPacket (increment)

private theorem p0 {x : Value} (h : le (atom 0) x) : 0≤x.v := by
  change (0:Int)*x.d≤x.v*1 at h
  rwa [zeroTimes,timesComm x.v 1,Int.one_mul] at h

private theorem n_mul {u v : Int} (a : 0≤u) (b : 0≤v) : 0≤u*v := by
  by_cases p : 0<u
  · have h := scale p b
    rwa [timesComm u 0,zeroTimes] at h
  rw [anti (order p) a,zeroTimes]
  exact refl _

private theorem n_pow {u : Int} (a : 0≤u) (n : Nat) : 0≤u^n := by
  cases n with
  | zero => exact weak (positive 0)
  | succ n =>
    have F := UnitPowerModulus.ipow_mono (show (0:Int)≤0 from refl _) a (n+1)
    rw [Int.pow_succ (0:Int),timesComm _ 0,zeroTimes] at F
    exact F

theorem secant_nonnegative (n : Nat) {x y : Value} (h : le (atom 0) x) (xy : le x y) :
    le (atom 0) (secant n x y) := by
  let P := x.v*y.d
  let Q := y.v*x.d
  have p : 0≤P := n_mul (p0 h) (weak y.pos)
  have F := (FinitePowerSecant.raw_endpoints n p xy).1
  change (0:Int)*(x.d*y.d)^n≤FinitePowerSecant.geom P Q n*1
  rw [zeroTimes,timesComm _ 1,Int.one_mul]
  exact tri (n_mul (weak (positive n)) (n_pow p n)) F

theorem bound_power (n : Nat) {x y b : Value} (h : le (atom 0) x) (xy : le x y) (yb : le y b) :
    Bounded (major (derivative n b)) (secant n x y) := by
  have p := major_bounds (derivative n b)
  have l : le (atom (-major (derivative n b))) (atom 0) := by
    change (-major (derivative n b))*1≤0*1
    rw [timesComm _ 1,Int.one_mul,zeroTimes]
    have q := negOrder (weak p.1)
    rwa [Int.neg_zero] at q
  exact ⟨transV l (secant_nonnegative n h xy),transV (BoundedPolynomialChart.power_cap n h xy yb) p.2.2⟩

def size (b A : Value) : List Term → Int
| [] => major A
| s::ss=>major (derivative (s.offset+1) b)*major s.coeff+size b A ss

theorem size_pos (b A : Value) (l : List Term) : 0<size b A l := by
  induction l with
  | nil => exact (major_bounds A).1
  | cons p ps ih =>
    have h := mulPos (major_bounds (derivative (p.offset+1) b)).1 (major_bounds p.coeff).1
    exact tri h (FiniteModulusSum.int_sum _ _ h ih).1

theorem bound_sec (b A : Value) (l : List Term) {x y : Value} (h : le (atom 0) x) (xy : le x y) (yb : le y b) :
    Bounded (size b A l) (sec A l x y) := by
  induction l with
  | nil => exact (major_bounds A).2
  | cons p ps ih =>
    exact FiniteIntervalBounds.bounded_add
      (FiniteIntervalBounds.bounded_mul (weak (major_bounds (derivative (p.offset+1) b)).1)
        (weak (major_bounds p.coeff).1) (bound_power (p.offset+1) h xy yb) (major_bounds p.coeff).2) ih

/-- Arbitrary signed finite coefficients are permitted on nonnegative
    rational windows. No primitive or derivative is assumed increasing. -/
theorem signed_control (C A : Value) (l : List Term) {a b : Value} (h : le (atom 0) a) :
    SecantProduct.Control (eval C A l) (sec A l) (deriv A l) a b
      (size b A l) (BoundedPolynomialTangent.budget (major b) l) := by
  have hb := major_bounds b
  have T := BoundedPolynomialTangent.computed hb.1 C A l
  refine ⟨weak (size_pos b A l),T.rate,fun x y _ _ _=>T.exact_increment x y,
    fun x _ _=>T.diagonal x,fun x y a b xy=>bound_sec _ _ _ (transV h a) (weak xy) b,?_,?_⟩
  · intro x ax xb
    have E := bound_sec b A l (transV h ax) (show le x x from refl _) xb
    have F := T.diagonal x
    exact ⟨GaugeReplay.carryLe rfl F E.1,GaugeReplay.carryLe F rfl E.2⟩
  · intro x y t ax yb xy xt ty
    exact T.error x y t (transV h ax) (transV yb hb.2.2) xy xt ty

abbrev O : Value := atom 0
abbrev I : Value := atom 1
def q1 : Value := ⟨1,4,positive 3⟩
def q3 : Value := ⟨3,4,positive 3⟩
def up : Value := ⟨3,32,positive 31⟩
def down : Value := ⟨-3,16,positive 15⟩
def terms : List Term := [⟨1,atom 2⟩,⟨0,atom (-3)⟩]
def P := eval O I terms
def D := deriv I terms
def G := ChartFreeSecantFTC.derivative D

private theorem const_cmp {x y : Value} (h : Same x y) : Agree (constant x) (constant y) := by
  have cmp {a b : Value} (p : Same a b) : RelationalTail.Below (constant a) (constant b) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ hb
    exact noLt (Spike.Stack.asle p) (RelationalTail.pos hj hb)
  exact ⟨cmp h,cmp h.symm⟩

theorem read_interval {a b q : Value} (l : le O a) (ab : lt a b) (h : Same (increment P a b) q) :
    Integrates G a b ∧ Agree (ordinary G a b) (constant q) := by
  have T := ChartFreeSecantFTC.readout ab (ChartFreeSecantFTC.dense D)
    (ChartFreeSecantFTC.local_width (signed_control O I terms l))
  have s : RelationalTail.Supply (constant (increment P a b)) :=
    fun n=>⟨_,n,Nat.le_refl _,rfl⟩
  exact ⟨T.1,NamedGraph.trans s T.2 (const_cmp h)⟩

theorem first : Integrates G O q1 ∧ Agree (ordinary G O q1) (constant up) :=
  read_interval (refl _) (show (0:Int)<1 from by decide) rfl
theorem middle : Integrates G q1 q3 ∧ Agree (ordinary G q1 q3) (constant down) :=
  read_interval (show (0:Int)≤1 from by decide) (show (4:Int)<12 from by decide) rfl
theorem last : Integrates G q3 I ∧ Agree (ordinary G q3 I) (constant up) :=
  read_interval (show (0:Int)≤3 from by decide) (show (3:Int)<4 from by decide) rfl
theorem whole : Integrates G O I ∧ Agree (ordinary G O I) (constant O) :=
  read_interval (refl _) (show (0:Int)<1 from by decide) rfl

#print axioms signed_control
#print axioms first
#print axioms middle
#print axioms last
#print axioms whole
end OscillatingCubicFTC

