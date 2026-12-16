import CompletedPuncturedOuter0030
import CompletedPuncturedCauchy0030
import CompletedSampleMargin0030
import CompletedSuffixQuotient0030
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleLocal0030
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedBivariatePolynomial0030 (evaluate)
open CompletedPuncturedOuter0030 (SampleAway)

theorem atRoot (p q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      (∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y → NamedMultiplicity2315.TailAway q u v Y →
        Supply (evaluate u v (NamedSynchronized0020.normalized p q k) X Y) ∧
        Cauchy (evaluate u v (NamedSynchronized0020.normalized p q k) X Y) ∧
        Close j (evaluate u v (NamedSynchronized0020.normalized p q k) X Y)
          (ReducedCompletionAgreement2330.raw p (stockSlot q k) u v X)) ∧
      (∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (evaluate u v (NamedLeadingBivariate0010.leading p q k) X Y) ∧
        Cauchy (evaluate u v (NamedLeadingBivariate0010.leading p q k) X Y)) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  have I (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have F (f : Row) := NamedRootWindow2230.root_iff f a b u v X I O B D.1 W
  have L : OrderAt q u v X k :=
    ⟨fun i J => (F (derivativeRow q i)).mp (K.1 i J),fun J => K.2 ((F _).mpr J)⟩
  have R := (F q).mp D
  have W' := SignedOrderCore.weak (T AB)
  refine ⟨u,v,A,T AB,C,?_,CompletedSuffixQuotient0030.regularized p q k Z W' R.1 G⟩
  intro j J
  obtain ⟨m,M,F'⟩ := CompletedPuncturedOuter0030.outer p q k Z W' R L G j J
  refine ⟨m,M,fun Y CY NY BY => ?_⟩
  have B' := CompletedSampleMargin0030.ofTailAway q BY
  obtain ⟨S,C'⟩ := F' Y CY NY B'
  exact ⟨S,(CompletedPuncturedCauchy0030.complete p q k W' R.1 CY B').2,C'⟩

#print axioms atRoot
end CoefficientPole.CompletedPoleLocal0030
