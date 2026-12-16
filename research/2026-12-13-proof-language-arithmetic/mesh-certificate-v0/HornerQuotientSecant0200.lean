import FiniteSecantProduct
import FiniteHornerDerivative
import SymbolicQuotientSecant0040
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace CoefficientPole.HornerQuotientSecant0200
open ModulusZone (Value)
open MovingWindow (atom)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open FiniteHornerDerivative (derivative)
open RationalProgram (inv)
open WindowSlope (area)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
local notation "M" => RealLinear.mul

def value (A B : List Value) (x : Value) := M (eval x A) (inv (eval x B))

def slope (A B : List Value) (x y : Value) :=
  M (add (M (secant x y A) (eval x B)) (neg (M (eval x A) (secant x y B))))
    (inv (M (eval x B) (eval y B)))

def deriv (A B : List Value) (x : Value) :=
  M (add (M (eval x (derivative A)) (eval x B)) (neg (M (eval x A) (eval x (derivative B)))))
    (inv (M (eval x B) (eval x B)))

private theorem negSame {x y : Value} (H : Same x y) : Same (neg x) (neg y) := by
  unfold Same OrientedCut.neg at *
  dsimp only at *
  rw [Int.neg_mul,Int.neg_mul,H]

theorem diagonal (A B : List Value) (x : Value) : Same (slope A B x x) (deriv A B x) :=
  prod (carryAdd (prod (FiniteHornerDerivative.diagonal x A) rfl)
    (negSame (prod rfl (FiniteHornerDerivative.diagonal x B)))) rfl

private theorem subCommon (a b c : Value) :
    Same (add (M a c) (neg (M b c))) (M (add a (neg b)) c) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,OrientedCut.neg,Int.mul_neg,
    Int.neg_mul,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem quotientDifference (a b c d : Value) (B : b.v≠0) (D : d.v≠0) :
    Same (add (M a (inv b)) (neg (M c (inv d))))
      (M (add (M a d) (neg (M c b))) (inv (M d b))) := by
  have H : (M d b).v≠0 := Int.mul_ne_zero D B
  have P := RationalCancellationRead2330.quotientSame a b (M a d) (M d b) B H
    (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  have Q := RationalCancellationRead2330.quotientSame c d (M c b) (M d b) D H
    (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  exact same_trans (carryAdd P (negSame Q)) (subCommon ..)

private theorem canceled (a b c d : Value) :
    Same (add (add (M b c) (neg (M a c))) (neg (add (M d a) (neg (M c a)))))
      (add (M b c) (neg (M a d))) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,OrientedCut.neg,Int.neg_add,
    Int.neg_neg,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- The exact rational quotient secant uses the two denominator readings,
    but no division by x−y: the certificate includes the diagonal. -/
theorem exact (A B : List Value) (x y : Value)
    (X : (eval x B).v≠0) (Y : (eval y B).v≠0) :
    Same (area x y (slope A B x y)) (add (value A B y) (neg (value A B x))) := by
  let c := M (eval x B) (eval y B)
  have F := FiniteSecantProduct.scale (FiniteHornerSecant.exact_change x y A) (eval x B)
  have G := FiniteSecantProduct.scale (FiniteHornerSecant.exact_change x y B) (eval x A)
  have ss : Same (area x y (neg (M (eval x A) (secant x y B))))
      (neg (area x y (M (secant x y B) (eval x A)))) := by
    simp [Same,area,RealLinear.mul,neg,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have J := same_trans (GaugeLedger.linear x y (M (secant x y A) (eval x B))
    (neg (M (eval x A) (secant x y B)))) (carryAdd F (same_trans ss (negSame G)))
  have Cross := same_trans J (canceled (eval x A) (eval y A) (eval x B) (eval y B))
  have Top : Same (area x y (slope A B x y))
      (M (area x y (add (M (secant x y A) (eval x B)) (neg (M (eval x A) (secant x y B))))) (inv c)) := by
    simp [slope,c,Same,area,RealLinear.mul,Int.mul_assoc]
  exact same_trans Top (same_trans (prod Cross rfl)
    (quotientDifference (eval y A) (eval y B) (eval x A) (eval x B) Y X).symm)

#print axioms diagonal
#print axioms exact
end CoefficientPole.HornerQuotientSecant0200
