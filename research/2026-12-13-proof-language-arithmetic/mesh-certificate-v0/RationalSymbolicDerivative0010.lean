import RationalSymbolicShift0005
import SymbolicLeadingReceipt0000
set_option autoImplicit false
namespace CoefficientPole.RationalSymbolicDerivative0010
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open SymbolicShift0000 (slot factorial derivativeFactorial)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedDerivativeOrder2320 (iter derivativeRow)
open IntegerRowArithmetic (scale scale_eval eval_identifies)
open MasonGuardRational (E read coeffEval scaleE)
open MasonGeneralRationalABC (Row)
local notation "M" => RealLinear.mul

/-- Pointwise derivative-to-symbolic-coefficient identity without requiring
    the center to be integral or choosing any normalized rational encoding. -/
theorem evalFactorial (p : List Int) (k : Nat) (x : Value) :
    Same (E x (iter p k)) (M (atom (factorial k)) (E x (slot p k))) := by
  have eq := eval_identifies (iter p k) (scale (factorial k) (slot p k))
    (fun t => by rw [scale_eval,derivativeFactorial])
  exact same_trans (coeffEval x _ _ eq) (scaleE x _ _)

theorem stockFactorial (p : Row) (k : Nat) (x : Value) :
    Same (read (derivativeRow p k) x)
      (M (atom (factorial k)) (read (stockSlot p k) x)) := by
  let s : Value := MasonGuardPacket.inverseStock p
  change Same (M s (E x (iter p.num k))) (M (atom (factorial k)) (M s (E x (slot p.num k))))
  exact same_trans (prod rfl (evalFactorial p.num k x)) (by
    change s.v * ((factorial k) * (E x (slot p.num k)).v) * (1 * (s.d * (E x (slot p.num k)).d)) =
      ((factorial k) * (s.v * (E x (slot p.num k)).v)) * (s.d * (1 * (E x (slot p.num k)).d))
    ac_rfl)

#print axioms evalFactorial
#print axioms stockFactorial
end CoefficientPole.RationalSymbolicDerivative0010
