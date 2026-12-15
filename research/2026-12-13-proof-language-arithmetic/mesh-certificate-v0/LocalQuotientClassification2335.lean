import RemovableLocalGuard2335
import EscapingNoCompletion2335
set_option autoImplicit false
namespace CoefficientPole.LocalQuotientClassification2335
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open ReducedCompletionAgreement2330 (punctured reduced)
open RationalReduction2325 (residualDen)
open LocalizedQuotientExtension2335 (Captures apartFromLocalGuard localized)

theorem guardEquivalent (q : Row) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (C : Center a b X) :
    NamedMultiplicity2315.TailAway q a b X ↔
      ∃ c d k, WindowSlope.le a c ∧ CutAudit.lt c d ∧ WindowSlope.le d b ∧
        Center c d X ∧ Captures a b c d X ∧ 0<k ∧
        BernsteinLocalMargin2140.NamedAway q c d k := by
  constructor
  · intro H
    obtain ⟨c,d,k,A,_,D,F,W,L,K,G⟩ :=
      RemovableLocalGuard2335.localCaptured q (SignedOrderCore.weak AB) C H
    exact ⟨c,d,k,A,F AB,D,W,L,K,G⟩
  · rintro ⟨c,d,k,_,_,_,_,L,K,G⟩
    exact apartFromLocalGuard q L K G

/-- A quantitative same-name receipt constructs a continuous local
    completion on the original punctured domain, even if the original
    full interval contains other, genuine poles. -/
theorem fromTailApart {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (C : Center a b X)
    (H : NamedMultiplicity2315.TailAway (residualDen R) a b X) :
    ∃ c d k, WindowSlope.le a c ∧ CutAudit.lt c d ∧ WindowSlope.le d b ∧
      Center c d X ∧ Captures a b c d X ∧ 0<k ∧
      BernsteinLocalMargin2140.NamedAway (residualDen R) c d k ∧
      Supply (punctured p q a b X) ∧
      Agree (punctured p q a b X) (reduced R c d X) := by
  obtain ⟨c,d,k,A,D,B,W,L,K,G⟩ := (guardEquivalent _ AB C).mp H
  exact ⟨c,d,k,A,D,B,W,L,K,G,localized R Q AB C W L K G⟩


#print axioms guardEquivalent
#print axioms fromTailApart
def FiniteCompletion (F : Family) : Prop :=
  ∃ G : Family, Supply G ∧ RelationalTail.Cauchy G ∧ Agree F G

theorem finiteOfTailApart {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (C : Center a b X)
    (H : NamedMultiplicity2315.TailAway (residualDen R) a b X) :
    FiniteCompletion (punctured p q a b X) := by
  obtain ⟨c,d,k,_,I,_,W,_,K,G,_,E⟩ := fromTailApart R Q AB C H
  let cs := MasonGuardPacket.coefficients (RationalReduction2325.residualNum R)
  let ds := MasonGuardPacket.coefficients (residualDen R)
  have F := NamedQuotient.completion cs ds (SignedOrderCore.weak I)
    K (BernsteinNamedFTC2145.transfer K G) W
  exact ⟨reduced R c d X,F.1,F.2.1,E⟩

/-- Exact conditional classification. The source evidence must supply
    a residual root or a tail-apartness receipt, not a general equality
    decision on completed names. -/
theorem exactFromReceipt {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (C : Center a b X)
    (H : NamedRootUniquenessInterface2225.RootAt (residualDen R) a b X ∨
      NamedMultiplicity2315.TailAway (residualDen R) a b X) :
    FiniteCompletion (punctured p q a b X) ↔
      NamedMultiplicity2315.TailAway (residualDen R) a b X := by
  constructor
  · rintro ⟨G,S,_,E⟩
    exact H.resolve_left (fun D => EscapingNoCompletion2335.actualNoCompletion R Q AB D S E)
  · exact finiteOfTailApart R Q AB C

#print axioms finiteOfTailApart
#print axioms exactFromReceipt
theorem completionIffCauchy {F : Family} (S : Supply F) :
    FiniteCompletion F ↔ RelationalTail.Cauchy F := by
  constructor
  · rintro ⟨G,T,_,E⟩
    exact (NamedGraph.trans T E ⟨E.2,E.1⟩).1
  · intro C
    exact ⟨F,S,C,⟨C,C⟩⟩

theorem cauchyFromReceipt {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (C : Center a b X)
    (H : NamedRootUniquenessInterface2225.RootAt (residualDen R) a b X ∨
      NamedMultiplicity2315.TailAway (residualDen R) a b X) :
    RelationalTail.Cauchy (punctured p q a b X) ↔
      NamedMultiplicity2315.TailAway (residualDen R) a b X :=
  (completionIffCauchy (ActualQuotientSingularity2330.originalSupply p q Q AB C)).symm.trans
    (exactFromReceipt R Q AB C H)

theorem independentLocalCompletion {F G H : Family} (S : Supply F)
    (E : Agree F G) (D : Agree F H) : Agree G H :=
  NamedGraph.trans S ⟨E.2,E.1⟩ D

#print axioms cauchyFromReceipt
#print axioms independentLocalCompletion
end CoefficientPole.LocalQuotientClassification2335
