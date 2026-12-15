import MonotoneMeshBudget
import SquareBoundedSubstitution
import SquareCellIdentity1605
set_option autoImplicit false
namespace CubicCellBudget
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same Sat same_trans delta)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open Spike.Stack (both transV symV negative)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel flip)
open CubicTiltFTC (cube sec)
open OptionalTailBudget (AbsAtMost)
open FiniteIntervalBounds (Bounded)
open RelationalTail (Sep)
variable {x y t u v W V : Value} {B : Int}

def width (x y : Value) := add y (neg x)
def weight (x : Value) := mul (atom 3) (mul x x)

private theorem mcomm (x y : Value) : mul x y=mul y x := by
  dsimp only [mul]; congr 1 <;> exact timesComm _ _

private theorem massoc (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

private theorem ml (h : 0<u.v) (p : le x y) : le (mul u x) (mul u y) := by
  have q := scale (mulPos h u.pos) p
  dsimp only [le,mul]
  simp only [timesComm,slide,switch] at q ⊢
  exact q

private theorem mr (h : 0<u.v) (p : le x y) : le (mul x u) (mul y u) := by
  rw [mcomm x u,mcomm y u]
  exact ml h p

private theorem coord (h : le (atom 1) x) : 0<x.v := by
  change 1*x.d≤x.v*1 at h
  rw [Int.one_mul,timesComm x.v 1,Int.one_mul] at h
  exact tri x.pos h

private theorem triple (R : Value) : Same (add (add R R) R) (mul (atom 3) R) := by
  dsimp only [Same,add,mul,AdjacentSplice.plus,atom]
  rw [Int.one_mul]
  conv => lhs; simp only [distribute,distributeLeft,slide,timesComm,switch,asc]
  conv => rhs; simp only [distribute,distributeLeft,slide,timesComm,switch,asc]
  have three (a : Int) : a+(a+a)=3*a := by
    rw [show (3:Int)=1+1+1 from rfl,distributeLeft,distributeLeft,Int.one_mul,asc]
  rw [three]
  conv => lhs; simp only [slide,timesComm,switch]

theorem diagonal (x : Value) : Same (sec x x) (weight x) := triple _

theorem endpoints (h : le (atom 1) x) (p : le x y) :
    le (weight x) (sec x y) ∧ le (sec x y) (weight y) := by
  have px := coord h
  have py := coord (transV h p)
  have m : le (mul x x) (mul x y) := ml px p
  have n : le (mul x y) (mul y y) := mr py p
  exact ⟨GaugeReplay.carryLe (diagonal x) rfl (both (both (refl _) m) (transV m n)),
    GaugeReplay.carryLe rfl (diagonal y) (both (both (transV m n) n) (refl _))⟩

private theorem wpos (h : lt x y) : 0<(width x y).v := by
  dsimp only [width,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg]
  exact (gap _ _).mp h

theorem area_width (x y u : Value) : Same (area x y u) (mul (width x y) u) := by
  dsimp only [Same,area,width,mul,add,AdjacentSplice.plus,delta,OrientedCut.neg]
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg]

private theorem aperture (a b : Value) :
    neg (add b (neg a)) = add a (neg b) := by
  rw [negative,OrientedCut.involution,symV]

theorem secant_error (ax : le (atom 1) x) (yb : le y (atom 2)) (xy : lt x y)
    (xt : le x t) (ty : le t y) :
    AbsAtMost (mul (width x y) (atom 12)) (add (sec x y) (neg (weight t))) := by
  obtain ⟨l,r⟩ := endpoints ax (weak xy)
  have L : le (weight x) (weight t) :=
    transV (endpoints ax xt).1 (endpoints ax xt).2
  have R : le (weight t) (weight y) :=
    transV (endpoints (transV ax xt) ty).1 (endpoints (transV ax xt) ty).2
  have p : AbsAtMost (add (weight y) (neg (weight x))) (add (sec x y) (neg (weight t))) := by
    refine ⟨both r (flip L),?_⟩
    rw [aperture (weight t) (sec x y)]
    exact both R (flip l)
  have cap : le (mul (add x y) (atom 3)) (atom 12) := by
    have h := mr (u:=atom 3) (show (0:Int)<3 from by decide) (both (transV (weak xy) yb) yb)
    exact h
  have d : Same (mul (width x y) (mul (add x y) (atom 3)))
      (add (weight y) (neg (weight x))) := by
    rw [←massoc]
    have e := same_trans (area_width x y (add x y)).symm (SquareTiltFTC.change_sq x y)
    have q := CubicTiltFTC.prod e (show Same (atom 3) (atom 3) from rfl)
    exact same_trans q (by
      rw [weight,weight,mcomm (atom 3) (mul y y),mcomm (atom 3) (mul x x)]
      exact QuadraticTiltFTC.dist _ _ _)
  have M := GaugeReplay.carryLe d rfl (ml (wpos xy) cap)
  exact ⟨transV p.1 M,transV p.2 M⟩

theorem averaged (x y u : Value) :
    Same (area (cube x) (cube y) u) (area x y (mul (sec x y) u)) := by
  have a := same_trans (area_width x y (sec x y)).symm (CubicIdentity.identity x y)
  have b := CubicTiltFTC.prod a (show Same u u from rfl)
  rw [massoc] at b
  have c := QuadraticTiltFTC.dist (cube y) (cube x) u
  refine same_trans (RealLinear.slope _ _ _) (same_trans c.symm ?_)
  exact same_trans b.symm (area_width _ _ _).symm

theorem balance (x y t u : Value) :
    Same (add (area x y (mul (weight t) u))
      (area x y (mul (add (sec x y) (neg (weight t))) u))) (area (cube x) (cube y) u) := by
  let S := mul (weight t) u
  let T := mul (sec x y) u
  have H : Same (mul (add (sec x y) (neg (weight t))) u) (add T (neg S)) :=
    QuadraticTiltFTC.dist (sec x y) (weight t) u
  have A := GaugeReplay.carryAdd (show Same S S from rfl) H
  rw [←Spike.Stack.assoc] at A
  exact same_trans (GaugeLedger.linear _ _ _ _).symm
    (same_trans (GaugeReplay.carryArea rfl rfl (same_trans A (cancel S T)))
    (averaged _ _ _).symm)

theorem signed_cell (hB : 0≤B) (hu : Bounded B u) (ax : le (atom 1) x)
    (yb : le y (atom 2)) (xy : lt x y) (xt : le x t) (ty : le t y) :
    AbsAtMost (area x y (mul (width x y) (atom (12*B))))
      (area x y (mul (add (sec x y) (neg (weight t))) u)) := by
  have p := secant_error ax yb xy xt ty
  have wp : 0<(mul (width x y) (atom 12)).v := mulPos (wpos xy) (by decide)
  obtain ⟨l,r⟩ := SquareBoundedSubstitution.abs_mul_int hB (weak wp) p hu
  rw [massoc] at l r
  change le _ (mul (width x y) (atom (12*B))) at l r
  have sign : Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign neg := .inr rfl
  exact ⟨Spike.Stack.Twin.Secant.Strip.increase xy l,
    (Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign.weight sign _ _ _).symm ▸
      Spike.Stack.Twin.Secant.Strip.increase xy r⟩

#print axioms secant_error
#print axioms averaged
#print axioms balance
#print axioms signed_cell
end CubicCellBudget
