import SymbolicShift0000
import HornerRecentering1130
import MasonGuardPacket1915
set_option autoImplicit false
namespace CoefficientPole.RationalSymbolicShift0005
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open SymbolicShift0000 (expand expandStep)
open IntegerRowArithmetic (plus product)
open MasonGuardRational (E productE plusE read)
open MasonGeneralRationalABC (Row)
local notation "M" => RealLinear.mul

private theorem step (x h : Value) (c : List Int) (f : List (List Int)) :
    Same (eval h ((expandStep c f).map (E x)))
      (eval h (HornerRecentering1130.step x (E x c) (f.map (E x)))) := by
  induction f generalizing c with
  | nil => rfl
  | cons g gs ih =>
    have V : Same (E x [0,1]) x := by
      simp [E,eval,Same,add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_assoc]
    have C (a b : Value) : Same (add a b) (add b a) := by
      simp [Same,add,AdjacentSplice.plus,Int.add_comm,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    have H : Same (E x (plus c (product [0,1] g))) (add (M x (E x g)) (E x c)) :=
      same_trans (plusE x c _) (same_trans (C _ _) (carryAdd
        (same_trans (productE x [0,1] g) (prod V rfl)) rfl))
    exact carryAdd (prod (show Same h h from rfl) (ih g)) H

theorem shift (p : List Int) (x h : Value) :
    Same (eval h ((expand p).map (E x))) (E (add x h) p) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have C : Same (E x [c]) (atom c) := by
      simp [E,eval,Same,add,AdjacentSplice.plus,RealLinear.mul,atom]
    exact same_trans (step x h [c] (expand cs)) (same_trans
      (HornerRecentering1130.step_eval x h _ _) (carryAdd (prod rfl ih) C))

theorem packet (p : Row) (x h : Value) :
    Same (M (MasonGuardPacket.inverseStock p) (eval h ((expand p.num).map (E x))))
      (eval (add x h) (MasonGuardPacket.coefficients p)) :=
  same_trans (prod rfl (shift p.num x h)) (MasonGuardPacket.readPacket p (add x h)).symm

#print axioms shift
#print axioms packet
end CoefficientPole.RationalSymbolicShift0005
