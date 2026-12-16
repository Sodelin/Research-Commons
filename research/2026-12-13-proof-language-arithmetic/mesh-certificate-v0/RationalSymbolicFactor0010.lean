import RationalSymbolicDerivative0010
import RationalShiftFactor0000
set_option autoImplicit false
namespace CoefficientPole.RationalSymbolicFactor0010
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open CubicTiltFTC (prod)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open SymbolicShift0000 (expand slot factorial positive)
open FormalMultiplicityOrigin1125 (Zero ExactOrder)
open NamedDerivativeOrder2320 (derivativeRow)
open RationalShiftFactor0000 (factor power zeroCode)
local notation "M" => RealLinear.mul

private theorem order (x : Value) (f : List (List Int)) (k : Nat)
    (low : ∀ j, j<k → Zero (E x (f[j]?.getD [])))
    (hi : ¬Zero (E x (f[k]?.getD []))) :
    ExactOrder k (f.map (E x)) := by
  induction k generalizing f with
  | zero =>
    cases f with
    | nil => exact (hi rfl).elim
    | cons g gs => exact hi
  | succ k ih =>
    cases f with
    | nil => exact (hi rfl).elim
    | cons g gs => exact ⟨low 0 (Nat.zero_lt_succ _), ih gs
        (fun j J => low (j+1) (Nat.succ_lt_succ J)) hi⟩

theorem factorStock (p : Row) (x h : Value) (k : Nat)
    (low : ∀ j, j<k → Zero (E x (slot p.num j)))
    (hi : ¬Zero (E x (slot p.num k))) :
    Same (read p (add x h)) (M (power h k)
      (M (MasonGuardPacket.inverseStock p) (eval h (((expand p.num).map (E x)).drop k)))) := by
  let s := MasonGuardPacket.inverseStock p
  let u := eval h (((expand p.num).map (E x)).drop k)
  exact same_trans (prod (x:=s) rfl (RationalSymbolicShift0005.shift p.num x h).symm)
    (same_trans (prod (x:=s) rfl (factor _ k (order x (expand p.num) k low hi) h))
        (show Same (M s (M (power h k) u)) (M (power h k) (M s u)) from by
          simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]))

private theorem zeroSame {u v : Value} (S : Same u v) : Zero u ↔ Zero v :=
  ⟨same_trans S.symm, same_trans S⟩

theorem derivativeZero (p : Row) (x : Value) (k : Nat) :
    Zero (read (derivativeRow p k) x) ↔ Zero (E x (slot p.num k)) := by
  let s := MasonGuardPacket.inverseStock p
  change Zero (M s (E x (NamedDerivativeOrder2320.iter p.num k))) ↔ _
  have R : Same (M s (E x (NamedDerivativeOrder2320.iter p.num k)))
      (M s (M (MovingWindow.atom (factorial k)) (E x (slot p.num k)))) :=
    prod rfl (RationalSymbolicDerivative0010.evalFactorial p.num k x)
  rw [zeroSame R,zeroCode,zeroCode]
  change p.den * (factorial k * (E x (slot p.num k)).v) = 0 ↔ _
  simp only [Int.mul_eq_zero, p.live, Int.ne_of_gt (positive k), false_or]

theorem factorFromDerivatives (p : Row) (x h : Value) (k : Nat)
    (low : ∀ j, j<k → Zero (read (derivativeRow p j) x))
    (hi : ¬Zero (read (derivativeRow p k) x)) :
    Same (read p (add x h)) (M (power h k)
      (M (MasonGuardPacket.inverseStock p) (eval h (((expand p.num).map (E x)).drop k)))) :=
  factorStock p x h k (fun j h => (derivativeZero p x j).mp (low j h))
    (fun H => hi ((derivativeZero p x k).mpr H))

#print axioms factorStock
#print axioms factorFromDerivatives
end CoefficientPole.RationalSymbolicFactor0010
