import OriginalRootReduction2340
import LocalQuotientClassification2335
import AlgebraicNameRead2340
set_option autoImplicit false
namespace CoefficientPole.KnownDenominatorSingularity2340
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedMultiplicity2315 (TailAway)
open MasonRawMultiplicityBasis (Basis)
open IntegerPseudoEuclid (Live)
open RationalReduction2325 (Result reduce residualDen residualNum Removable)
open WindowSlope (le)
open RelationalTail (Family Supply Late Cauchy)
open ReducedCompletionAgreement2330 (punctured)
open ReducedPoleGrowth2330 (Beyond)
open LocalQuotientClassification2335 (FiniteCompletion)

/-- Any other polynomial at a known root of a nonzero polynomial has a
    constructive zero-or-quantitative-apartness judgment. The required
    basis is computed, not supplied. -/
theorem algebraicRead (p q : Row) (P : Live p.num)
    {a b : Value} (O : le a b) {X : Family} (D : RootAt p a b X) :
    (RootAt q a b X ∧ ¬TailAway q a b X) ∨
    (TailAway q a b X ∧ ¬RootAt q a b X) := by
  rcases OriginalRootReduction2340.classifyAtOriginal (OriginalRootReduction2340.basisFromLive p P) q O D with R|A
  · exact Or.inl ⟨R,RationalReduction2325.rootNotApart O R⟩
  · exact Or.inr ⟨A,fun R => RationalReduction2325.rootNotApart O R A⟩

/-- At any known zero of the original live denominator the actual gcd
    compiler derives the finite-limit versus genuine-pole distinction.
    No separate branch receipt or margin is demanded. -/
theorem actual (p q : Row) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X) :
    let R := reduce p q Q
    (Removable R a b X ∧ FiniteCompletion (punctured p q a b X)) ∨
    (RootAt (residualDen R) a b X ∧ ¬RootAt (residualNum R) a b X ∧
      (∀ M : Int, ∃ n, ∀ v, Late (punctured p q a b X) n v → Beyond M v) ∧
      ¬FiniteCompletion (punctured p q a b X)) := by
  let R := reduce p q Q
  have O := SignedOrderCore.weak AB
  rcases OriginalRootReduction2340.quotientClassify (OriginalRootReduction2340.basisFromLive q Q) R O D with ⟨Z,N⟩|⟨M,_⟩
  · exact Or.inr ⟨Z,N,(ActualQuotientSingularity2330.actualPole R Q AB Z).2,
      fun ⟨_,S,_,E⟩ => EscapingNoCompletion2335.actualNoCompletion R Q AB Z S E⟩
  · exact Or.inl ⟨M,LocalQuotientClassification2335.finiteOfTailApart R Q AB D.1 M.2.2.2⟩

theorem completedExactlyRemovable (p q : Row) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X) :
    FiniteCompletion (punctured p q a b X) ↔ Removable (reduce p q Q) a b X := by
  constructor
  · intro E
    rcases actual p q Q AB D with L|R
    · exact L.1
    · exact False.elim (R.2.2.2 E)
  · intro H
    exact LocalQuotientClassification2335.finiteOfTailApart _ Q AB D.1 H.2.2.2

theorem cauchyExactlyRemovable (p q : Row) (Q : Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X) :
    Cauchy (punctured p q a b X) ↔ Removable (reduce p q Q) a b X :=
  (LocalQuotientClassification2335.completionIffCauchy
    (ActualQuotientSingularity2330.originalSupply p q Q AB D.1)).symm.trans
      (completedExactlyRemovable p q Q AB D)

#print axioms algebraicRead
#print axioms actual
#print axioms completedExactlyRemovable
#print axioms cauchyExactlyRemovable
end CoefficientPole.KnownDenominatorSingularity2340
