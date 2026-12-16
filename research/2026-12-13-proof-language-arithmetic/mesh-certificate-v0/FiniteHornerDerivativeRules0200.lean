import TaylorJetDerivative0150
import PolynomialIntegralLinearity
import PolynomialIntegralScalar
set_option autoImplicit false
namespace CoefficientPole.FiniteHornerDerivativeRules0200
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open FiniteHornerDerivative (diagonal derivative)
open PolynomialIntegralLinearity (merge eval_add)
open PolynomialIntegralScalar (coefficients eval_scale)
open HigherQuotientRemainder0050 (head step evalStep)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

def D (h : Value) (A : List Value) : Value := secant h h A

theorem readsDerivative (h : Value) (A : List Value) : Same (D h A) (eval h (derivative A)) :=
  diagonal h A

private theorem zadd (a : Value) : Same (add (atom 0) a) a := by
  simp [Same,add,AdjacentSplice.plus,atom,Int.mul_comm]

private theorem addz (a : Value) : Same (add a (atom 0)) a := by
  simp [Same,add,AdjacentSplice.plus,atom,Int.mul_comm]

private theorem zd (c : Value) : Same (M (atom 0) c) (atom 0) := by
  simp [Same,RealLinear.mul,atom]

private theorem dist (a b c : Value) : Same (M a (add b c)) (add (M a b) (M a c)) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem group (a b c d : Value) :
    Same (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  simp only [Same,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem distRight (a b c : Value) : Same (add (M a c) (M b c)) (M (add a b) c) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem slide (a b c : Value) : Same (M a (M b c)) (M (M a b) c) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc]

theorem mergeD (h : Value) (A B : List Value) :
    Same (D h (merge A B)) (add (D h A) (D h B)) := by
  induction A generalizing B with
  | nil => rw [merge]; exact (zadd _).symm
  | cons a as I =>
    cases B with
    | nil => exact (addz _).symm
    | cons b bs =>
      change Same (add (eval h (merge as bs)) (M h (D h (merge as bs))))
        (add (add (eval h as) (M h (D h as))) (add (eval h bs) (M h (D h bs))))
      exact same_trans (carryAdd (eval_add ..) (prod rfl (I bs)))
        (same_trans (carryAdd rfl (dist ..)) (group ..))

theorem scaleD (h c : Value) (A : List Value) :
    Same (D h (coefficients c A)) (M (D h A) c) := by
  induction A with
  | nil => exact (zd _).symm
  | cons a as I =>
    change Same (add (eval h (coefficients c as)) (M h (D h (coefficients c as))))
      (M (add (eval h as) (M h (D h as))) c)
    exact same_trans (carryAdd (eval_scale ..) (prod rfl I))
      (same_trans (carryAdd rfl (slide ..)) (distRight ..))

theorem consD (h : Value) (A : List Value) :
    Same (D h A) (add (eval h A.tail) (M h (D h A.tail))) := by
  cases A with
  | nil => exact (same_trans (carryAdd rfl (by simp [Same,RealLinear.mul,atom,D,secant])) (zadd _)).symm
  | cons a as => rfl

theorem stepD (B A : List Value) (h : Value) :
    Same (D h (step B A))
      (add (M (D h A.tail) (head B)) (M (D h B.tail) (neg (head A)))) :=
  same_trans (mergeD ..) (carryAdd (scaleD ..) (scaleD ..))

private theorem firstAlg (a b x y dx dy h : Value) :
    Same (M b (add x (M h dx)))
      (add (M a (add y (M h dy)))
        (add (add (M x b) (M y (neg a))) (M h (add (M dx b) (M dy (neg a)))))) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,neg,Int.mul_add,Int.add_mul,
    Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- Differentiate one pseudo-division stage, with no nonzero guard.
    All terms are exact diagonal secants of finite rational Horner lists. -/
theorem firstD (B A : List Value) (h : Value) :
    Same (M (head B) (D h A))
      (add (M (head A) (D h B)) (add (eval h (step B A)) (M h (D h (step B A))))) :=
  same_trans (prod rfl (consD ..)) (same_trans (firstAlg ..)
    (carryAdd (prod rfl (consD ..).symm) (carryAdd (evalStep ..).symm (prod rfl (stepD ..).symm))))

#print axioms mergeD
#print axioms scaleD
#print axioms firstD
end CoefficientPole.FiniteHornerDerivativeRules0200
