import MasonBasisCoverage1940
set_option autoImplicit false
namespace CoefficientPole.MasonConstantDenominator
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open AdjacentSplice (Same)
open ListDegree (lastDegree)
open MasonGeneralRationalABC (Row)
open MasonBasisCoverage (computed constantBasis)
open MasonGuardRational (read)
open MasonSquarefreeSupport (support)

theorem supportUnit {p : Row} (H : lastDegree p.num=some 0) (x : Value) :
    Same (atom 1) (read (support (computed H)) x) := by
  simp [Same,atom,MasonGuardRational.read,support,constantBasis H,StockDerivativeStrip.orderedProduct,
    MasonGuardRational.E,FiniteHornerModulus.eval,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus]

theorem verifyConstant {p : Row} (H : lastDegree p.num=some 0) {a b : Value} (ab : le a b) :
    ∃ (k : Int) (s : RationalProgram.Tree),
      RationalProgram.verify a b s
        (.recip k (QuotientPacket.expression (MasonGuardPacket.coefficients p))) = true :=
  MasonGuardBox.checkedFromSupport (computed H) 0
    (by rw [constantBasis H]; exact Nat.le_refl _) ab (n:=1) (by decide)
    (fun x _=>SquarefreeGuardTransfer.same_away (by decide) (supportUnit H x) (.inl (by decide)))

private theorem safeInputs (p : Row) (a b : Value) :
    RationalProgram.Safe a b (QuotientPacket.expression (MasonGuardPacket.coefficients p)) := by
  induction MasonGuardPacket.coefficients p with
  | nil => exact True.intro
  | cons c cs ih => exact ⟨⟨True.intro,ih⟩,True.intro⟩

theorem rejectZero {p : Row} (H : MasonRawMultiplicityBasis.compute p.num=none) {a b : Value}
    (ab : le a b) (n : Int) (s : RationalProgram.Tree) :
    RationalProgram.verify a b s
      (.recip n (QuotientPacket.expression (MasonGuardPacket.coefficients p))) = false := by
  cases C : RationalProgram.verify a b s
      (.recip n (QuotientPacket.expression (MasonGuardPacket.coefficients p))) with
  | false => rfl
  | true =>
    obtain ⟨_,N,A⟩ := RationalProgram.sound C
    have E := MasonGuardPacket.readPacket p a
    have Z := MasonBasisCoverage.allZeroReads p H a
    have W := SquarefreeGuardTransfer.same_away N E (by
      rw [←QuotientPacket.expression_eval]
      exact A a ⟨Int.le_refl _,ab⟩)
    unfold RationalProgram.Away at W
    rw [Z] at W
    rcases W with W|W <;> simp at W <;> exact False.elim (Int.not_le.mpr (read p a).pos W)

#print axioms verifyConstant
#print axioms rejectZero
end CoefficientPole.MasonConstantDenominator
