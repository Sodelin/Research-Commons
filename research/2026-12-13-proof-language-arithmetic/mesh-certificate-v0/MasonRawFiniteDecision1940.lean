import MasonBasisCoverage1940
import MasonConstantDenominator1940
import FiniteSquarefreeDecision1935
set_option autoImplicit false
namespace CoefficientPole.MasonRawFiniteDecision
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore (refl)
open MasonGeneralRationalABC (Row)
open MasonBasisCoverage (classify allZeroReads)
open MasonGuardRational (read)

/-- Every raw signed rational row on an ordered rational window receives
    a verified finite-scan outcome. Checked basis data is computed inside
    the proof, not required as an input. -/
theorem window (p : Row) {a b : Value} (ab : le a b) :
    FiniteSquarefreeDecision.Answer p a b := by
  cases classify p.num with
  | identicallyZero Z E =>
    exact .inr (.inl ⟨a,⟨refl _,ab⟩,allZeroReads p E a⟩)
  | nonzero n D B E => exact FiniteSquarefreeDecision.window B ab

/-- A true constant has no need to enter the sign-search branch.
    The zero polynomial returns an actual zero, not unknown. -/
theorem endpoints (p : Row) {a b : Value} (ab : le a b) :
    (MasonRawMultiplicityBasis.compute p.num=none →
      (read p a).v=0 ∧
      ∀ (n : Int) (s : RationalProgram.Tree),
        RationalProgram.verify a b s
          (.recip n (QuotientPacket.expression (MasonGuardPacket.coefficients p)))=false) ∧
    (ListDegree.lastDegree p.num=some 0 →
      ∃ (n : Int) (s : RationalProgram.Tree),
        RationalProgram.verify a b s
          (.recip n (QuotientPacket.expression (MasonGuardPacket.coefficients p)))=true) :=
  ⟨fun H=>⟨allZeroReads p H a,MasonConstantDenominator.rejectZero H ab⟩,
   fun H=>MasonConstantDenominator.verifyConstant H ab⟩

#print axioms window
#print axioms endpoints
end CoefficientPole.MasonRawFiniteDecision
