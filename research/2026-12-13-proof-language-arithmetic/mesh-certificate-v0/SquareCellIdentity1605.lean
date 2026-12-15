import AffineTaggedTransport
set_option autoImplicit false
namespace SquareCellIdentity
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open RealLinear (mul)
open EndpointMotion (add)
open WindowSlope (area)
open SignedOrderCore PairArithmetic

theorem averaged (x y w : Value) :
    Same (area (mul x x) (mul y y) w) (area x y (mul (add x y) w)) := by
  dsimp only [Same,area,AdjacentSplice.delta,mul,add,AdjacentSplice.plus]
  conv =>
    lhs
    simp only [timesComm,slide,switch,timesSub,subTimes,distribute,distributeLeft]
  conv =>
    rhs
    simp only [timesComm,slide,switch,timesSub,subTimes,distribute,distributeLeft]
  symm
  conv =>
    lhs
    arg 1
    rw [comm]
  have c (a b v : Int) : a+v-(b+v)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  exact c _ _ _

def defect (x y t w : Value) : Value :=
  mul (add (add x y) (OrientedCut.neg (add t t))) w

/-- Actual image cell equals derivative-weighted cell plus an explicit
    signed correction: source width times w times (x+y−2t). -/
theorem balance (x y t w : Value) :
    Same (add (area x y (mul (add t t) w)) (area x y (defect x y t w)))
      (area (mul x x) (mul y y) w) := by
  let S := mul (add t t) w
  let T := mul (add x y) w
  have H : Same (defect x y t w) (add T (OrientedCut.neg S)) :=
    QuadraticTiltFTC.dist (add x y) (add t t) w
  have A : Same (add S (defect x y t w)) T := by
    have u := GaugeReplay.carryAdd (show Same S S from rfl) H
    have e : add S (add T (OrientedCut.neg S)) = add (add S T) (OrientedCut.neg S) :=
      (Spike.Stack.assoc _ _ _).symm
    exact same_trans u (e ▸ Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel S T)
  exact same_trans (GaugeLedger.linear x y S (defect x y t w)).symm
    (same_trans (GaugeReplay.carryArea rfl rfl A) (averaged x y w).symm)

open OrientedCut (neg)
open WindowSlope (le)
open Spike.Stack (assoc symV negative both)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel flip)

private theorem shrink (x y : Value) : Same
    (add (add x y) (neg (add x x))) (add y (neg x)) := by
  rw [negative,←assoc]
  exact GaugeReplay.carryAdd (cancel x y) rfl

theorem tag_width {x y t : Value} (xt : le x t) (ty : le t y) :
    le (add x (neg y)) (add (add x y) (neg (add t t))) ∧
    le (add (add x y) (neg (add t t))) (add y (neg x)) := by
  have e : le (add x y) (add x y) := Spike.Stack.asle rfl
  have L : Same (add (add x y) (neg (add y y))) (add x (neg y)) := by
    rw [symV x y]
    exact shrink y x
  exact ⟨GaugeReplay.carryLe L rfl (both e (flip (both ty ty))),
    GaugeReplay.carryLe rfl (shrink x y) (both e (flip (both xt xt)))⟩

#print axioms tag_width
#print axioms balance
#print axioms averaged
end SquareCellIdentity
