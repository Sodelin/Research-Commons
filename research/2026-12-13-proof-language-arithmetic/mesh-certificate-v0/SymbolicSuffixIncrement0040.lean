import NamedBivariateQuotientCongr0035
import SymbolicResidual0015
set_option autoImplicit false
namespace CoefficientPole.SymbolicSuffixIncrement0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open MasonGuardPacket (inverseStock)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicShift0000 (expand slot)
open SymbolicResidual0015 (disp)
open NamedLeadingBivariate0010 (suffix)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
local notation "M" => RealLinear.mul

private theorem swapMul (a b c : Value) : Same (M a (M b c)) (M b (M a c)) := by
  simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem swapAdd (a b : Value) : Same (add a b) (add b a) := by
  simp [Same,add,AdjacentSplice.plus,Int.add_comm,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem dist (a b c : Value) : Same (M a (add b c)) (add (M a b) (M a c)) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.add_mul,Int.mul_add,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem expandOnce (s x h : Value) (ls : List (List Int)) (k : Nat) :
    Same (M s (eval h ((ls.drop k).map (E x))))
      (add (M s (E x (ls[k]?.getD []))) (M h (M s (eval h ((ls.drop (k+1)).map (E x)))))) := by
  induction k generalizing ls with
  | zero =>
    cases ls with
    | nil => simp [E,eval,Same,RealLinear.mul,add,AdjacentSplice.plus,atom]
    | cons c cs =>
      change Same (M s (add (M h (eval h (cs.map (E x)))) (E x c)))
        (add (M s (E x c)) (M h (M s (eval h (cs.map (E x))))))
      exact same_trans (dist ..) (same_trans (swapAdd ..) (carryAdd rfl (swapMul ..)))
  | succ k ih =>
     cases ls with
     | nil => simp [E,eval,Same,RealLinear.mul,add,AdjacentSplice.plus,atom]
     | cons c cs => exact ih cs

/-- One exact finite step in the regularized denominator, valid at
    arbitrary rational center and target. No nonzero or root assumption. -/
theorem increment (p : Row) (k : Nat) (x y : Value) :
    Same (suffix p k x y)
      (add (read (stockSlot p k) x) (M (disp x y) (suffix p (k+1) x y))) :=
  expandOnce (inverseStock p) x (disp x y) (expand p.num) k

theorem diagonalIncrement (p : Row) (k : Nat) (x y : Value) :
    Same (suffix p k x y) (add (suffix p k x x) (M (disp x y) (suffix p (k+1) x y))) :=
  same_trans (increment p k x y) (carryAdd
    (same_trans (NamedLeadingBivariate0010.diagonal p k x) (MasonGuardPacket.readPacket (stockSlot p k) x)).symm rfl)

#print axioms increment
#print axioms diagonalIncrement
end CoefficientPole.SymbolicSuffixIncrement0040
