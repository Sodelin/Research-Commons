import CompletedNumeratorOrder0130
import NumeratorOrderCatalog0130
import LaurentLeadingSign0130
import TaylorRemainderLimit0100
set_option autoImplicit false
namespace CoefficientPole.LaurentOrderReadout0130
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open TaylorRemainderLimit0100 (coefficientName)

abbrev slot (p q : Row) (k j : Nat) (a b : Value) (X : Family) :=
  coefficientName p q 0 k j a b X

def First (p q : Row) (l k : Nat) (a b : Value) (X : Family) : Prop :=
  (∀ j, j<l → Agree (slot p q k j a b X) (constant (atom 0))) ∧
  (¬ Agree (slot p q k l a b X) (constant (atom 0)))

/-- Once the completed coefficient readout is known, cancellation of the
    entire negative part is exactly the nonnegative first-exponent test.
    No claim that coefficients after the first survivor are nonzero. -/
theorem negativePartVanishes (p q : Row) (l k : Nat) (a b : Value) (X : Family)
    (S : First p q l k a b X) :
    (∀ j, j<k → Agree (slot p q k j a b X) (constant (atom 0))) ↔ k≤l := by
  constructor
  · intro H
    exact Nat.le_of_not_gt (fun E => S.2 (H l E))
  · exact fun H j J => S.1 j (Nat.lt_of_lt_of_le J H)

theorem centerCase (p q : Row) (l k : Nat) (a b : Value) (X : Family)
    (S : First p q l k a b X) (H : k≤l) :
    Agree (slot p q k k a b X) (constant (atom 0)) ↔ k<l := by
  constructor
  · intro G
    rcases Nat.lt_or_eq_of_le H with T|E
    · exact T
    · exact False.elim (S.2 (E ▸ G))
  · exact S.1 k

/-- The center status of the series and actual punctured quotient agree
    once the first coefficient pattern has been verified. -/
theorem matchesFinite (p q : Row) (P : IntegerPseudoEuclid.Live p.num)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : NamedRootUniquenessInterface2225.RootAt q a b X) {l k : Nat}
    (L : IntrinsicRootOrder2320.OrderAt p a b X l)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) (S : First p q l k a b X) :
    (∀ j, j<k → Agree (slot p q k j a b X) (constant (atom 0))) ↔
      LocalQuotientClassification2335.FiniteCompletion
        (ReducedCompletionAgreement2330.punctured p q a b X) :=
  (negativePartVanishes p q l k a b X S).trans
    (QuotientOrderComparison0000.finiteExactly p q P Q AB D L K).symm

theorem shiftedZeroAlias (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : NamedContinuity.Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (SymbolicLeadingReceipt0000.stockSlot q k) a b n) :
    Agree (coefficientName p q l k 0 a b X) (LaurentLeadingSign0130.leading p q l k a b X) := by
  let C := coefficientName p q l k 0 a b X
  let F := NamedBivariateGuard0030.quotient (NamedLeadingBivariate0010.suffix p l)
    (NamedLeadingBivariate0010.suffix q k)
  have CS := ControlledQuotientJets0050.completed p q l k 0 N O H G
  obtain ⟨t,T⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  obtain ⟨FS,FC⟩ := NamedBivariateGuard0030.completion O H H
    (NamedLeadingBivariate0010.suffixControl p l) (NamedLeadingBivariate0010.suffixControl q k)
    (Int.mul_pos (SignedOrderCore.positive 1) N) ⟨t,T⟩
  have E : Agree (NamedBivariatePolynomial0030.evaluate a b F X X) C := by
    apply (RelationalTail.same_iff FS CS.1 FC CS.2).mpr
    apply JoinAudit.exact_enough FS CS.1 FC CS.2
    intro i
    obtain ⟨x,L,U,W⟩ := NamedContinuity.approximate O H (SignedOrderCore.positive i)
    refine ⟨F x x,_,⟨i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,W,W,rfl⟩,
      ⟨i,Nat.le_refl _,x,x,⟨L,U⟩,⟨L,U⟩,W,W,rfl⟩,?_⟩
    let v := HigherQuotientRemainder0050.head (HigherQuotientRemainder0050.slots q k x)
    have P : AdjacentSplice.Same v (RationalShiftFactor0000.power v 1) := by
      simp [RationalShiftFactor0000.power,MovingWindow.atom,AdjacentSplice.Same,RealLinear.mul]
    exact CubicTiltFTC.prod (ControlledQuotientJets0050.denominatorHead p l x).symm
      (WindowPacket.inv_same (AdjacentSplice.same_trans (ControlledQuotientJets0050.denominatorHead q k x).symm P))
  exact NamedGraph.trans (NamedBivariatePolynomial0030.supply O H H)
    ⟨E.2,E.1⟩ (LaurentLeadingSign0130.diagonal p q l k O H N G)

theorem assemble (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : NamedContinuity.Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (SymbolicLeadingReceipt0000.stockSlot q k) a b n)
    (P : NamedMultiplicity2315.TailAway (SymbolicLeadingReceipt0000.stockSlot p l) a b X)
    (Z : ∀ j, j<l → Agree (slot p q k j a b X) (constant (atom 0)))
    (T : Agree (slot p q k l a b X) (coefficientName p q l k 0 a b X)) :
    First p q l k a b X ∧
      Agree (slot p q k l a b X) (LaurentLeadingSign0130.leading p q l k a b X) := by
  have A := shiftedZeroAlias p q l k N O H G
  have S := (ControlledQuotientJets0050.completed p q l k 0 N O H G).1
  have B := NamedGraph.trans S T A
  obtain ⟨U,_,d,D,V⟩ := LaurentLeadingSign0130.atCenter p q l k O H N G P
  exact ⟨⟨Z,fun E => LaurentLeadingSign0130.notZero U D V (NamedGraph.trans
    (ControlledQuotientJets0050.completed p q 0 k l N O H G).1 ⟨B.2,B.1⟩ E)⟩,B⟩

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (L : IntrinsicRootOrder2320.OrderAt p a b X l)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      NamedContinuity.Center u v X ∧ First p q l k u v X ∧
      Agree (slot p q k l u v X) (LaurentLeadingSign0130.leading p q l k u v X) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,n,A,B,C,T,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have inc (x : Value) (J : WindowOscillation.InWindow x u v) : WindowOscillation.InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have E (f : Row) := NamedRootWindow2230.root_iff f a b u v X inc O B D.1 W
  have L' : IntrinsicRootOrder2320.OrderAt p u v X l :=
    ⟨fun i J => (E _).mp (L.1 i J),fun J => L.2 ((E _).mpr J)⟩
  have P := LaurentLeadingSign0130.restrictTail inc (SymbolicLeadingReceipt0000.stockedAway p q l Q O D L)
  have F := CompletedNumeratorOrder0130.leadingFromOrder p q l k N B W G L'
  have V := CompletedNumeratorOrder0130.lowerVanish p q l k N B W G L'
  obtain ⟨R,S⟩ := assemble p q l k N B W G P V F
  exact ⟨u,v,A,T AB,C,W,R,S⟩

/-- A live numerator and denominator and a certified center root
    suffice: both orders are derived from the source rows. -/
theorem fromRoot (p q : Row) (P : IntegerPseudoEuclid.Live p.num)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : NamedRootUniquenessInterface2225.RootAt q a b X) :
    ∃ l k, IntrinsicRootOrder2320.OrderAt p a b X l ∧
      IntrinsicRootOrder2320.OrderAt q a b X k ∧
      ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
        NamedContinuity.Center u v X ∧ First p q l k u v X ∧
        Agree (slot p q k l u v X) (LaurentLeadingSign0130.leading p q l k u v X) ∧
        ((∀ j, j<k → Agree (slot p q k j u v X) (constant (atom 0))) ↔
          LocalQuotientClassification2335.FiniteCompletion
            (ReducedCompletionAgreement2330.punctured p q a b X)) := by
  obtain ⟨l,L,_,_,_⟩ := NumeratorOrderCatalog0130.classified p q P Q (SignedOrderCore.weak AB) D
  obtain ⟨k,K,_,_,_⟩ := NumeratorOrderCatalog0130.classified q q Q Q (SignedOrderCore.weak AB) D
  obtain ⟨u,v,A,B,C,H,F,E⟩ := atRoot p q l k Q AB D L K
  have Z := (negativePartVanishes p q l k u v X F).trans
    (QuotientOrderComparison0000.finiteExactly p q P Q AB D L K).symm
  exact ⟨l,k,L,K,u,v,A,B,C,H,F,E,Z⟩

#print axioms fromRoot
#print axioms atRoot
#print axioms assemble
#print axioms shiftedZeroAlias
#print axioms negativePartVanishes
#print axioms centerCase
#print axioms matchesFinite
end CoefficientPole.LaurentOrderReadout0130
