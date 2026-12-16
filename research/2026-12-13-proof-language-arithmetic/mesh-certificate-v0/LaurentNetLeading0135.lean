import CompletedJointCorrection0135
import LaurentDeflatedContinuity0135
import NumeratorOrderCatalog0130
set_option autoImplicit false
namespace CoefficientPole.LaurentNetLeading0135
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center clip)
open NamedGraph (Agree)
open MetricChart (Close)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open WindowOscillation (InWindow)
open IsolatedPoleGuard0035 (Apart)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open LaurentDeflatedContinuity0135 (regular)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)

abbrev scaled (p q : Row) (l k : Nat) (u v : Value) (X Y : Family) :=
  evaluate u v (CompletedJointCorrection0135.netNormalized p q l k) X Y
abbrev coefficient := LaurentLeadingSign0130.leading

def Limit (p q : Row) (l k : Nat) (u v : Value) (X : Family) : Prop :=
  ∀ e : Int, 0<e → ∃ d : Int, 0<d ∧ ∀ Y, Center u v Y → Close d X Y → Apart X Y →
    Supply (scaled p q l k u v X Y) ∧ Cauchy (scaled p q l k u v X Y) ∧
    Agree (scaled p q l k u v X Y) (regular p q l k u v X Y) ∧
    Close e (scaled p q l k u v X Y) (coefficient p q l k u v X)

/-- The exact scale of the original quotient extends to the first
    nonzero Laurent coefficient, with no isolated-root premise. -/
theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (L : OrderAt p a b X l) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      Limit p q l k u v X ∧
      (∃ d r : Int, 0<d ∧ 0<r ∧
        ((PositiveTail d (coefficient p q l k u v X) ∧
          ∀ Y, Center u v Y → Close r X Y → Apart X Y → PositiveTail (2*d) (scaled p q l k u v X Y)) ∨
         (NegativeTail d (coefficient p q l k u v X) ∧
          ∀ Y, Center u v Y → Close r X Y → Apart X Y → NegativeTail (2*d) (scaled p q l k u v X Y)))) := by
  obtain ⟨u,v,n,A,B,C,H,N,G,U,F,d,r,DP,RP,V⟩ := LaurentDeflatedContinuity0135.atRoot p q l k Q AB D L K
  have O := SignedOrderCore.weak B
  have inc (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have E (f : Row) := NamedRootWindow2230.root_iff f a b u v X inc (SignedOrderCore.weak AB) O D.1 H
  have L' : OrderAt p u v X l := ⟨fun i I => (E _).mp (L.1 i I),fun J => L.2 ((E _).mpr J)⟩
  have K' : OrderAt q u v X k := ⟨fun i I => (E _).mp (K.1 i I),fun J => K.2 ((E _).mpr J)⟩
  obtain ⟨g,GP,Guard⟩ := CompletedTwoMargin0125.completed q k O H K' N G
  have N2 := Int.mul_pos (SignedOrderCore.positive 1) N
  have Exact (Y : Family) (HY : Center u v Y) (CY : Close g X Y) (Y0 : Apart X Y) :=
    CompletedJointCorrection0135.completed p q l k O H HY L' K' Y0
      (CompletedSampleMargin0030.ofTailAway q (Guard Y HY CY Y0)) N2
      ⟨0,fun _ ⟨_,_,x,y,WX,WY,_,_,E⟩ => E ▸ U x y WX WY⟩
  have Limit' : Limit p q l k u v X := by
    intro e EP
    have EP2 := Int.mul_pos (SignedOrderCore.positive 1) EP
    obtain ⟨s,SP,S⟩ := F (2*e) EP2
    refine ⟨max g s,Int.lt_of_lt_of_le GP (Int.le_max_left ..),fun Y HY CY Y0 => ?_⟩
    obtain ⟨RS,RC,Near⟩ := S Y HY (clip SP (Int.le_max_right ..) CY)
    obtain ⟨SS,_,A⟩ := Exact Y HY (clip GP (Int.le_max_left ..) CY) Y0
    exact ⟨SS,(NamedGraph.trans RS A ⟨A.2,A.1⟩).1,A,
      NamedContinuity.join RS (NamedContinuity.close_of_agree A EP2) Near⟩
  have S : Supply (coefficient p q l k u v X) :=
    NamedQuotient.supply O H (QuotientPacket.val (MasonGuardPacket.coefficients (stockSlot p l))
      (MasonGuardPacket.coefficients (stockSlot q k)))
  obtain ⟨j,JP,J⟩ := Limit' (2*d) (Int.mul_pos (SignedOrderCore.positive 1) DP)
  refine ⟨u,v,A,B,C,H,Limit',d,j,DP,JP,?_⟩
  rcases V with ⟨A,_⟩|⟨B,_⟩
  · exact .inl ⟨A,fun Y HY CY AY => (LaurentDeflatedContinuity0135.carrySign S (J Y HY CY AY).2.2.2).1 A⟩
  · exact .inr ⟨B,fun Y HY CY AY => (LaurentDeflatedContinuity0135.carrySign S (J Y HY CY AY).2.2.2).2 B⟩

theorem fromRoot (p q : Row) (P : IntegerPseudoEuclid.Live p.num)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : RootAt q a b X) :
    ∃ l k u v, OrderAt p a b X l ∧ OrderAt q a b X k ∧
      WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      Limit p q l k u v X := by
  obtain ⟨l,L,_,_,_⟩ := NumeratorOrderCatalog0130.classified p q P Q (SignedOrderCore.weak AB) D
  obtain ⟨k,K,_,_,_⟩ := NumeratorOrderCatalog0130.classified q q Q Q (SignedOrderCore.weak AB) D
  obtain ⟨u,v,A,B,C,H,T,_⟩ := atRoot p q l k Q AB D L K
  exact ⟨l,k,u,v,L,K,A,B,C,H,T⟩
#print axioms atRoot
#print axioms fromRoot
end CoefficientPole.LaurentNetLeading0135
