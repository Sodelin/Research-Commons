import RationalTaylorReserve1920
import SignedHornerControl1830
import FiniteHornerDerivative
set_option autoImplicit false
namespace SignedHornerTaylor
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
open OptionalTailBudget (AbsAtMost)
open FiniteIntervalBounds (Bounded)
open GaugeReplay (carryLe carryAdd)
open WindowPacket (neg_same)
open CubicTiltFTC (prod)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open FiniteHornerDerivative (derivative)
open SignedHornerControl (budget)
open Spike.Stack (assoc symV)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)

private theorem mul_comm' (x y : Value) : mul x y = mul y x := by
  unfold mul
  congr 1 <;> exact timesComm _ _

private theorem mul_assoc' (x y z : Value) : mul (mul x y) z = mul x (mul y z) := by
  unfold mul
  congr 1 <;> exact slide _ _ _

private theorem mul_neg' (x y : Value) : neg (mul x y) = mul x (neg y) := by
  unfold OrientedCut.neg mul
  congr 1
  exact (timesNeg _ _).symm

private theorem mul_le' {w x y : Value} (W : 0<w.v) (L : le x y) :
    le (mul w x) (mul w y) := by
  have q := scale (mulPos W w.pos) L
  dsimp only [le,mul] at *
  simpa only [slide,switch,timesComm] using q

private theorem abs_transport {w p q : Value} (E : Same p q) (h : AbsAtMost w p) :
    AbsAtMost w q :=
  ⟨carryLe E rfl h.1,carryLe (neg_same E) rfl h.2⟩

def residual (cs : List Value) (x y t : Value) : Value :=
  mul (width x y) (add (secant x y cs) (neg (eval t (derivative cs))))

def squareBudget (M : Int) (cs : List Value) (x y : Value) : Value :=
  mul (mul (width x y) (width x y)) (atom (budget M cs))

theorem bound {M : Int} (hm : 0<M) (cs : List Value) {x y t : Value}
    (xy : lt x y) (bx : Bounded M x) (by_ : Bounded M y) (bt : Bounded M t)
    (xt : le x t) (ty : le t y) :
    AbsAtMost (squareBudget M cs x y) (residual cs x y t) := by
  have e := FiniteHornerDerivative.diagonal t cs
  have err := abs_transport (carryAdd (show Same (secant x y cs) (secant x y cs) from rfl) (neg_same e))
    (SignedHornerControl.local_error hm cs xy bx by_ bt xt ty)
  have P : 0 < (width x y).v := by
    change 0 < y.v*x.d + (-x.v)*y.d
    rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg]
    exact (gap _ _).mp xy
  have pos := mul_le' P err.1
  have negb := mul_le' P err.2
  unfold squareBudget residual
  refine ⟨?_,?_⟩
  · rwa [mul_assoc']
  rw [mul_neg',mul_assoc']
  exact negb

theorem change (cs : List Value) (x y t : Value) :
    Same (add (mul (width x y) (eval t (derivative cs))) (residual cs x y t))
      (add (eval y cs) (neg (eval x cs))) := by
  let W := width x y
  let T := mul W (secant x y cs)
  let S := mul W (eval t (derivative cs))
  have H : Same (residual cs x y t) (add T (neg S)) := by
    unfold residual
    change Same (mul W (add (secant x y cs) (neg (eval t (derivative cs)))))
      (add (mul W (secant x y cs)) (neg (mul W (eval t (derivative cs)))))
    rw [mul_comm' W, mul_comm' W (secant x y cs),
      mul_comm' W (eval t (derivative cs))]
    exact QuadraticTiltFTC.dist _ _ _
  have A := carryAdd (show Same S S from rfl) H
  rw [←assoc] at A
  exact same_trans A (same_trans (cancel S T)
    (same_trans (area_width x y _).symm (FiniteHornerSecant.exact_change x y cs)))

private theorem recenter {x y l r : Value}
    (E : Same (add l r) (add y (neg x))) : Same y (add (add x l) r) := by
  have C := carryAdd (show Same x x from rfl) E
  rw [←assoc,←assoc] at C
  exact (same_trans C (cancel x y)).symm

theorem right_read (cs : List Value) (t y : Value) :
    Same (eval y cs)
      (add (add (eval t cs) (mul (width t y) (eval t (derivative cs)))) (residual cs t y t)) :=
  recenter (change cs t y t)

theorem left_read (cs : List Value) (x t : Value) :
    Same (eval x cs)
      (add (add (eval t cs) (neg (mul (width x t) (eval t (derivative cs))))) (neg (residual cs x t t))) := by
  have C := neg_same (change cs x t t)
  rw [Spike.Stack.negative,Spike.Stack.negative,OrientedCut.involution,symV (neg (eval t cs))] at C
  exact recenter C

theorem even_reads (cs : List Value) {x t y : Value} (E : Same (width x t) (width t y)) :
    Same (eval x cs)
      (add (add (eval t cs) (neg (mul (width t y) (eval t (derivative cs))))) (neg (residual cs x t t))) ∧
    Same (eval y cs)
      (add (add (eval t cs) (mul (width t y) (eval t (derivative cs)))) (residual cs t y t)) :=
  ⟨same_trans (left_read cs x t) (carryAdd (carryAdd rfl (neg_same (prod E rfl))) rfl),
    right_read cs t y⟩

#print axioms bound
#print axioms change
#print axioms even_reads
end SignedHornerTaylor
