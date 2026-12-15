import BoundedPowerTagError1750
import PolynomialTangentRank1745
import PolynomialTangentOptimal1745
set_option autoImplicit false
namespace BoundedPolynomialTangent
open ModulusZone (Value)
open WindowSlope (le area)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open CubicCellBudget (width area_width)
open OptionalTailBudget (AbsAtMost abs_add)
open FiniteIntervalBounds (Bounded)
open GaugeReplay (carryLe carryAdd carryArea)
open WindowPacket (neg_same)
open CubicTiltFTC (prod)

private theorem dist (a b c : Value) :
    Same (mul (add a b) c) (add (mul a c) (mul b c)) := by
  dsimp only [Same,mul,add,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,timesComm,switch] <;> exact refl _

private theorem eadd (a b c d : Value) :
    Same (add (add a b) (neg (add c d))) (add (add a (neg c)) (add b (neg d))) := by
  rw [Spike.Stack.negative,Spike.Stack.exchange]
  rfl

private theorem assoc_m (a b c : Value) : mul (mul a b) c=mul a (mul b c) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

private theorem comm_m (a b : Value) : mul a b=mul b a := by
  dsimp only [mul]; congr 1 <;> exact timesComm _ _

private theorem atom_add (p q : Int) : Same (atom (p+q)) (add (atom p) (atom q)) := by
  dsimp only [Same,atom,add,AdjacentSplice.plus]
  conv => lhs; simp only [timesComm _ 1,Int.one_mul]
  conv => rhs; simp only [timesComm _ 1,Int.one_mul]
private theorem abs_cast {A B X Y : Value} (c : Same A B) (d : Same X Y)
    (p : AbsAtMost B Y) : AbsAtMost A X :=
  ⟨carryLe d.symm c.symm p.1,carryLe (neg_same d).symm c.symm p.2⟩

private theorem mass (x y p u : Value) :
    Same (area x y (mul p u)) (mul (area x y p) u) := by
  refine same_trans (area_width x y _) ?_
  rw [←assoc_m]
  exact prod (area_width x y p).symm rfl

private theorem width_nonneg {x y : Value} (h : lt x y) : 0≤(width x y).v := by
  dsimp only [width,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [RationalProgram.nt,←Int.sub_eq_add_neg]
  exact weak ((gap _ _).mp h)
private theorem times_nonneg {x y : Int} (hx : 0≤x) (hy : 0≤y) : 0≤x*y := by
  by_cases z : 0<x
  · have p := scale z hy
    rwa [timesComm x 0,zeroTimes] at p
  rw [anti (order z) hx,zeroTimes]
  exact refl _

/-- Remainder certificates count neither cells nor partitions. The rate is
    a nonnegative multiplier of the *actual local width*. -/
structure Tilt (bound : Int) (P : Value → Value) (S : Value → Value → Value) (D : Value → Value) (C : Int) : Prop where
  rate : 0≤C
  exact_increment : ∀ x y, Same (area x y (S x y)) (add (P y) (neg (P x)))
  diagonal : ∀ x, Same (S x x) (D x)
  error : ∀ x y t, le (atom 0) x → le y (atom bound) → lt x y → le x t → le t y →
    AbsAtMost (mul (width x y) (atom C)) (add (S x y) (neg (D t)))

variable {bound : Int}

theorem combine {P Q D E : Value→Value} {S T : Value→Value→Value} {C M : Int}
    (h : Tilt bound P S D C) (k : Tilt bound Q T E M) :
    Tilt bound (fun t=>add (P t) (Q t)) (fun x y=>add (S x y) (T x y))
      (fun t=>add (D t) (E t)) (C+M) := by
  refine ⟨orderJoin h.rate k.rate,?_,fun x=>carryAdd (h.diagonal x) (k.diagonal x),?_⟩
  · intro x y
    exact same_trans (GaugeLedger.linear _ _ _ _)
      (same_trans (carryAdd (h.exact_increment x y) (k.exact_increment x y)) (eadd _ _ _ _).symm)
  · intro x y t ax yb xy xt ty
    have p := abs_add (h.error x y t ax yb xy xt ty) (k.error x y t ax yb xy xt ty)
    apply abs_cast _ (eadd _ _ _ _) p
    rw [comm_m (width x y),comm_m (width x y),comm_m (width x y)]
    exact same_trans (prod (atom_add _ _) rfl) (dist _ _ _)

theorem scale_tilt {P D : Value→Value} {S : Value→Value→Value} {C M : Int} {c : Value}
    (h : Tilt bound P S D C) (m : 0≤M) (w : Bounded M c) :
    Tilt bound (fun t=>mul (P t) c) (fun x y=>mul (S x y) c) (fun t=>mul (D t) c) (C*M) := by
  refine ⟨times_nonneg h.rate m,?_,fun x=>prod (h.diagonal x) rfl,?_⟩
  · intro x y
    exact same_trans (mass _ _ _ _) (same_trans (prod (h.exact_increment x y) rfl) (QuadraticTiltFTC.dist _ _ _))
  · intro x y t ax yb xy xt ty
    have p := SquareBoundedSubstitution.abs_mul_int m
      (times_nonneg (width_nonneg xy) h.rate) (h.error x y t ax yb xy xt ty) w
    rw [assoc_m] at p
    exact abs_cast rfl (QuadraticTiltFTC.dist _ _ _).symm p

theorem power_tilt (positive_bound : 0<bound) (n : Nat) :
    Tilt bound (UnitPowerModulus.power (n+2)) (FinitePowerSecant.secant (n+1))
      (FinitePowerSecant.derivative (n+1)) (PowerIntegral.coefficient n * bound^n) :=
  ⟨weak (mulPos (mulPos (positive (n+1)) (positive n)) (UnitPowerModulus.ipow_pos positive_bound n)),FinitePowerSecant.exact_increment (n+1),
    FinitePowerSecant.diagonal (n+1),fun _ _ _=>BoundedPowerTagError.actual n bound⟩

private theorem self_diff (x : Value) : Same (add x (neg x)) (atom 0) := by
  have h := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x (atom 0)
  rw [Spike.Stack.symV x (atom 0),Spike.Stack.ze] at h
  exact h

private theorem zero_mul (x : Value) : Same (mul x (atom 0)) (atom 0) := by
  dsimp only [Same,mul,atom]
  rw [timesComm x.v 0,zeroTimes,zeroTimes,zeroTimes]

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

theorem affine_tilt (C A : Value) :
    Tilt bound (fun x=>add (mul x A) C) (fun _ _=>A) (fun _=>A) 0 := by
  refine ⟨refl _,?_,fun _=>rfl,?_⟩
  · intro x y
    have E := same_trans (eadd (mul y A) C (mul x A) C)
      (same_trans (carryAdd rfl (self_diff C)) (neutral _))
    exact same_trans (RealLinear.slope x y A) E.symm
  · intro x y t _ _ _ _ _
    apply abs_cast (zero_mul (width x y)) (self_diff A)
    exact ⟨refl _,refl _⟩

open PolynomialWidth (Term eval sec deriv)

def budget (bound : Int) (l : List Term) : Int :=
  match l with
  | [] => 0
  | p::ps => (PowerIntegral.coefficient p.offset * bound^p.offset) * FiniteScalarModulus.major p.coeff + budget bound ps

theorem computed (positive_bound : 0<bound) (C A : Value) (l : List Term) :
    Tilt bound (eval C A l) (sec A l) (deriv A l) (budget bound l) := by
  induction l with
  | nil => exact affine_tilt C A
  | cons p ps ih =>
    have b := FiniteScalarModulus.major_bounds p.coeff
    exact combine (scale_tilt (power_tilt positive_bound p.offset) (weak b.1) b.2) ih

open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans delta)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
open Spike.Stack (assoc transV symV)
open GaugeReplay (carryLe carryAdd carrySep)
open NonnegativePolynomialChart (Nonnegative z o)
open PolynomialWidth (Term eval sec deriv)
open PositivePolynomialInterval (positive_left)
open PolynomialTangentRank (difference_sep)
open CubicCellBudget (width)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)

open PolynomialTangentOptimal (R)

private theorem against_R (j : Int) (hj : 0<j) (v : Value) :
    le (R j hj) v ↔ Sep j z v := by
  dsimp only [le,R,RelationalTail.Sep,z,atom]
  rw [Int.one_mul,timesComm v.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,
    timesComm v.v j]

private theorem width_to_le {a b : Value} {j : Int} (h : 0<j) (e : Sep j a b) : le (add a (R j h)) b := by
  have p := (against_R j h _).mpr ((difference_sep j a b).mp e)
  have q : Same (add a (width a b)) b := by
    change Same (add a (add b (neg a))) b
    rw [←assoc]
    exact cancel a b
  exact carryLe rfl q (Spike.Stack.monotone _ p)

private theorem right_sep (a : Value) {j : Int} (hj : 0<j) : Sep j a (add a (R j hj)) := by
  have E : Sep j z (R j hj) := (against_R j hj _).mp (refl _)
  rw [symV a (R j hj)]
  exact GaugeReplay.carrySep (show Same (add z a) a from by rw [Spike.Stack.ze];rfl) rfl
    ((FamilyFTC.shiftSep z (R j hj) a j).mpr E)

private theorem floor_sample {a : Value} {f : Value→Value} {s : Value} {j D : Int}
    (hj : 0<j) (hD : 0<D) (h : Same (area a (add a (R j hj)) s) (width (f a) (f (add a (R j hj)))))
    (e : Sep (j*D) (f a) (f (add a (R j hj)))) : le (R D hD) s := by
  have w := same_trans (CubicCellBudget.area_width _ _ s) (CubicTiltFTC.prod (cancel a (R j hj)) rfl)
  have t := carrySep rfl (same_trans h.symm w) ((difference_sep _ _ _).mp e)
  change 1*(j*s.d)≤(j*D)*((1*s.v)*1-0*(j*s.d)) at t
  rw [Int.one_mul,Int.one_mul,timesComm s.v 1,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,
    Int.neg_zero,Int.add_zero,slide,timesComm D s.v] at t
  change 1*s.d≤s.v*D
  rw [Int.one_mul]
  exact unscale hj t

private theorem ceiling_test {s : Value} {C j D : Int}
    (hj : 0<j) (hD : 0<D) (v : D*s.v<s.d) (h : C*D*s.d<j) :
    lt (add s (mul (R j hj) (atom C))) (R D hD) := by
  have d : 1≤s.d-D*s.v := (gap _ _).mp v
  have p := scale hj d
  rw [timesComm j 1,Int.one_mul] at p
  have q := weakStrict (refl (C*D*s.d)) h
  have r : C*D*s.d<j*(s.d-D*s.v) := tri q p
  apply (gap _ _).mpr
  change 0 < 1*(s.d*(j*1)) - (s.v*(j*1)+(1*C)*s.d)*D
  rw [Int.one_mul,Int.one_mul,timesComm j 1,Int.one_mul,distributeLeft]
  have a := (gap _ _).mp r
  rw [timesSub,Int.sub_eq_add_neg,Int.sub_eq_add_neg] at a
  rw [Int.sub_eq_add_neg,flipSum,←PairArithmetic.asc]
  simp only [slide,timesComm,switch] at a ⊢
  exact a

/-- Necessary: test with exact source gap 1/j immediately above a. No
    division-based rounding or real limit enters the obstruction. -/
theorem necessary (C A : Value) (l : List Term) {a b : Value}
    (ha : 0<a.v) (ab : lt a b) {D : Int} (hD : 0<D)
    (J : ∀ j : Int,0<j → ∀ x y,le a x → le y b → Sep j x y →
      Sep (j*D) (eval C A l x) (eval C A l y)) :
    (deriv A l a).d≤D*(deriv A l a).v := by
  apply order
  intro bad
  let s := deriv A l a
  let bound := FiniteScalarModulus.major b
  have ⟨bound_pos,_,b1⟩ := FiniteScalarModulus.major_bounds b
  let B := budget bound l
  let W := a.d*b.d
  let N := (B*D)*s.d
  let j := (W+N)+1
  have m := computed bound_pos C A l
  have W0 : 0<W := mulPos a.pos b.pos
  have N0 : 0≤N := by
    have a := rightScale s.pos (rightScale hD m.rate)
    rwa [zeroTimes,zeroTimes] at a
  have Wle : W≤W+N := by
    have q := orderJoin (refl W) N0
    rwa [Int.add_zero] at q
  have Nle : N≤W+N := by
    have q := orderJoin (weak W0) (refl N)
    rwa [comm 0 N,Int.add_zero] at q
  have plus : W+N<j := by
    apply (gap _ _).mpr
    dsimp only [j]
    rw [comm (W+N) 1,Int.sub_eq_add_neg,PairArithmetic.asc, inverse,Int.add_zero]
    exact positive 0
  have hj : 0<j := tri W0 (tri Wle (weak plus))
  let y := add a (R j hj)
  have s0 := right_sep a hj
  have yb : le y b := width_to_le hj (by
    have h := scale hj (show 1≤delta b a from (gap _ _).mp ab)
    rw [timesComm j 1,Int.one_mul] at h
    exact tri (tri Wle (weak plus)) h)
  have xy := RelationalTail.pos hj s0
  let S := sec A l a y
  have target := J j hj a y (refl _) yb s0
  have lower := floor_sample hj hD (m.exact_increment a y) target
  obtain ⟨e,_⟩ := m.error a y a (positive_left ha) (transV yb b1) xy (refl _) (weak xy)
  have upper : le S (add s (mul (R j hj) (atom B))) := by
    have p := Spike.Stack.monotone s e
    rw [←assoc] at p
    exact carryLe (cancel s S) (carryAdd rfl (CubicTiltFTC.prod (cancel a (R j hj)) rfl)) p
  exact noLt (transV lower upper) (ceiling_test hj hD bad (weakStrict Nle plus))

theorem iff_fixed (C A : Value) (l : List Term) (H : Nonnegative l) {a b : Value}
    (ha : 0<a.v) (ab : lt a b) {D : Int} (hD : 0<D) :
    (∀ j : Int,0<j → ∀ x y,le a x → le y b → Sep j x y →
      Sep (j*D) (eval C A l x) (eval C A l y)) ↔ (deriv A l a).d≤D*(deriv A l a).v :=
  ⟨necessary C A l ha ab hD,fun r j hj x y hxy _ e=>
    PolynomialTangentRank.lift ((PolynomialWidth.computed C A l).exact_increment x y)
      (PositivePolynomialSecant.floor A l H ha hxy (weak (RelationalTail.pos hj e)))
      hj (mulPos hj hD) (by rw [slide];exact scale hj r) e⟩


theorem least_integer (C A : Value) (l : List Term) (H : Nonnegative l) {a b : Value}
    (ha : 0<a.v) (ab : lt a b) (hp : 0<(deriv A l a).v) {D : Int} (hD : 0<D) :
    (∀ j : Int,0<j → ∀ x y,le a x → le y b → Sep j x y →
      Sep (j*D) (eval C A l x) (eval C A l y)) ↔
        PolynomialTangentRank.ceiling (deriv A l a).d (deriv A l a).v≤D :=
  (iff_fixed C A l H ha ab hD).trans (PolynomialTangentRank.ceiling_iff hp).symm

#print axioms computed
#print axioms necessary
#print axioms iff_fixed
#print axioms least_integer
end BoundedPolynomialTangent

