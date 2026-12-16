import FiniteSingularPart0000
import CancelledHoleAudit2325
import RationalShiftFactor0000
set_option autoImplicit false
namespace CoefficientPole.IntegerJetRationalRead0050
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open MovingWindow (atom)
open EndpointMotion (add)
open MasonGuardRational (E coeffEval plusE productE scaleE)
open IntegerRowArithmetic (plus scale product)
open PolynomialPowerWronskian (timesPower)
open RationalShiftFactor0000 (power)
open FiniteSingularPart0000 (head compute)
local notation "M" => RealLinear.mul

private theorem identityRead (h : Value) : Same (E h [0,1]) h := by
  simp [E,FiniteHornerModulus.eval,Same,RealLinear.mul,add,AdjacentSplice.plus,atom,Int.mul_assoc]

private theorem timesPowerRead (P : List Int) (h : Value) (k : Nat) :
    Same (E h (timesPower [0,1] P k)) (M (power h k) (E h P)) := by
  induction k with
  | zero =>
    simp [timesPower,power,Same,RealLinear.mul,atom]
  | succ k I =>
    exact same_trans (productE h _ _)
      (same_trans (prod (identityRead h) I)
        (by simp [power,Same,RealLinear.mul,Int.mul_assoc]))

/-- The division-free integer compiler's arbitrary-order identity holds for
    exact rational displacements, not just its original integer tests. -/
theorem certificate (B N : List Int) (k : Nat) (h : Value) :
    Same (M (atom (head B^k)) (E h N))
      (add (M (E h B) (E h (compute B k N).1))
        (M (power h k) (E h (compute B k N).2))) := by
  have A := (scaleE h (head B^k) N).symm
  have X := coeffEval h (scale (head B^k) N)
    (plus (product B (compute B k N).1) (timesPower [0,1] (compute B k N).2 k))
    (FiniteSingularPart0000.exactCoefficients B N k)
  exact same_trans A (same_trans X
    (same_trans (plusE h _ _) (carryAdd (productE h _ _) (timesPowerRead _ h k))))

theorem quotientCertificate (B N : List Int) (k : Nat) (h : Value)
    (H : (E h B).v≠0) :
    let b := RationalProgram.inv (E h B)
    Same (M (atom (head B^k)) (M (E h N) b))
      (add (E h (compute B k N).1)
        (M (power h k) (M (E h (compute B k N).2) b))) := by
  dsimp only
  let d := E h B
  let b := RationalProgram.inv d
  let p := E h (compute B k N).1
  let r := E h (compute B k N).2
  let w := power h k
  let a := atom (head B^k)
  let z := E h N
  have assoc (x y z : Value) : Same (M x (M y z)) (M (M x y) z) := by
    simp [Same,RealLinear.mul,Int.mul_assoc]
  have dist (x y z : Value) : Same (M (add x y) z) (add (M x z) (M y z)) := by
    simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  exact same_trans (assoc a z b) (same_trans
    (prod (certificate B N k h) rfl) (same_trans (dist (M d p) (M w r) b)
      (carryAdd (CancelledHoleAudit2325.cancel_mul_inv d p H) (assoc w r b).symm)))

#print axioms quotientCertificate
#print axioms certificate
end CoefficientPole.IntegerJetRationalRead0050
