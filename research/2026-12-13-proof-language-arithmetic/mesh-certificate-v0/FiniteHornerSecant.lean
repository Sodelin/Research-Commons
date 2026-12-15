import CubicPolynomialIdentity
import FiniteHornerModulus
set_option autoImplicit false
namespace FiniteHornerSecant
open ModulusZone (Value)
open WindowSlope (area)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open Spike.Stack (exchange negative assoc symV)
open Spike.Stack.Twin.Secant.Strip.Survey.Directed (cancel)
open SignedOrderCore PairArithmetic
open FiniteHornerModulus (eval)

private theorem com_mul (x y : Value) : mul x y = mul y x := by
  have ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at h d;cases h;cases d;rfl
  exact ext (timesComm x.v y.v) (timesComm x.d y.d)

private theorem cancel_middle (z a b : Value) :
    Same (add (add z (neg a)) (add b (neg z))) (add b (neg a)) := by
  have eq : add (add z (neg a)) (add b (neg z)) =
      add (add z (add b (neg a))) (neg z) := by
    rw [assoc,←assoc (neg a),symV (neg a),←assoc]
  rw [eq]
  exact cancel _ _

theorem step (x y v w s h : Value)
    (e : Same (area x y s) (add w (neg v))) :
    Same (area x y (add v (mul y s)))
      (add (add (mul y w) h) (neg (add (mul x v) h))) := by
  have d : area x y (mul y s) = mul (area x y s) y := by
    rw [com_mul y s]
    dsimp only [area,mul]
    congr 1 <;> exact (slide _ _ _).symm
  have m : Same (area x y (mul y s)) (add (mul w y) (neg (mul v y))) := by
    rw [d]
    exact same_trans (QuadraticTiltFTC.cm e y) (QuadraticTiltFTC.dist _ _ _)
  have t := same_trans (GaugeLedger.linear x y v (mul y s))
    (carryAdd (RealLinear.slope x y v) m)
  rw [com_mul w y,com_mul v y] at t
  have r := same_trans t (cancel_middle (mul y v) (mul x v) (mul y w))
  rw [negative,←assoc,assoc _ h,symV h,←assoc,symV _ h]
  exact same_trans r (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _).symm

def secant (x y : Value) : List Value → Value
  | [] => atom 0
  | _::t => add (eval x t) (mul y (secant x y t))

theorem exact_change (x y : Value) (cs : List Value) :
    Same (area x y (secant x y cs)) (add (eval y cs) (neg (eval x cs))) := by
  induction cs with
  | nil =>
    dsimp only [Same,secant,eval,area,atom,add,AdjacentSplice.plus,OrientedCut.neg]
    calc
      _ = (0:Int)*(1*1) := congrArg (fun n : Int => n*(1*1)) (Int.mul_zero _)
      _ = 0 := zeroTimes _
      _ = _ := (zeroTimes (y.d*x.d*1)).symm
  | cons c t ih => exact step x y (eval x t) (eval y t) (secant x y t) c ih

#print axioms step
#print axioms exact_change
end FiniteHornerSecant
