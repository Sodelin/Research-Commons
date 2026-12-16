import ReciprocalDerivativeMargin0410
import ProductReciprocal0405
import CofinalSameAgreement0215
set_option autoImplicit false
namespace CoefficientPole.ReciprocalNameInvolution0415
open ModulusZone (Value)
open CutHost (Point)
open MovingWindow (atom)
open RelationalTail (Lower)
open RationalProgram (inv)
open NamedGraph (Agree)
open RealGrid (guess)
open CompletedRationalCoordinate0330 (reciprocal reciprocalReady recipLate)

theorem positiveReadout {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v) (L : X.L a) (U : X.U b) :
    Lower (guess (ReciprocalCutPoint0350.point A B L U)) (atom 0) := by
  let Y := ReciprocalCutPoint0350.point A B L U
  have R := (ReciprocalCutPoint0350.endpoints A B L U).1
  have Q := ReciprocalOrder0330.invPositive B
  have T : CutAudit.lt (atom 0) (inv b) := by
    change 0*(inv b).d < (inv b).v*1
    simpa only [Int.zero_mul,Int.mul_one] using Q
  exact RealGrid.lower (CutAudit.down Y.core (SignedOrderCore.weak T) R)

/-- Inverting the name of the reciprocal cut agrees with the original
    completed name. It is not a synchronization convention: common
    exact reciprocal pairs exist at arbitrarily high precision. -/
theorem involution {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v) (L : X.L a) (U : X.U b) :
    Agree (reciprocal (guess (ReciprocalCutPoint0350.point A B L U))) (guess X) := by
  let Y := ReciprocalCutPoint0350.point A B L U
  have R := RealGrid.ready Y
  have S := RealGrid.ready X
  obtain ⟨k,K,⟨i,I⟩,_⟩ := ReciprocalDerivativeMargin0410.modulus R.1 (positiveReadout A B L U)
  have G : CompletedRationalCoordinate0330.Guard (guess Y) k :=
    ⟨i,fun v V => .inl (I v V)⟩
  have Q := reciprocalReady R.1 R.2 K G
  apply CofinalSameAgreement0215.agree Q.2 S.2
  intro n
  obtain ⟨x,XP,X0,Y0⟩ := ProductReciprocal0405.cofinal A B L U n
  exact ⟨inv (inv x),x,recipLate.mpr ⟨inv x,Y0,rfl⟩,X0,
    by rw [ReciprocalOrder0330.involution XP]; rfl⟩

#print axioms positiveReadout
#print axioms involution
end CoefficientPole.ReciprocalNameInvolution0415
