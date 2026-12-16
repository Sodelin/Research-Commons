import NetParityLate0145
import LaurentNetLeading0135
set_option autoImplicit false
namespace CoefficientPole.LaurentOriginalSign0145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Lower Upper)
open NamedContinuity (Center clip)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open LaurentNetLeading0135 (scaled coefficient)
open LaurentNetParity0135 (count)
open CompletedPoleParity0045 (Positive Negative)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open ReducedCompletionAgreement2330 (raw)
open IsolatedPoleGuard0035 (Apart)
open SignedOrderCore (positive)

def Side (X Y : Family) (l k : Nat) (P N : Prop) :=
  ((∃ r, Upper X r ∧ Lower Y r) → P) ∧
  ((∃ r, Lower X r ∧ Upper Y r) →
    (∀ j, count l k=j+j → P) ∧ (∀ j, count l k=j+j+1 → N))

def SignRule (p q : Row) (l k : Nat) (u v : Value) (X : Family) :=
  ∃ d r : Int, 0<d ∧ 0<r ∧
    ((PositiveTail d (coefficient p q l k u v X) ∧
      ∀ Y, Center u v Y → Close r X Y →
        Side X Y l k (Positive (raw p q u v Y)) (Negative (raw p q u v Y))) ∨
     (NegativeTail d (coefficient p q l k u v X) ∧
      ∀ Y, Center u v Y → Close r X Y →
        Side X Y l k (Negative (raw p q u v Y)) (Positive (raw p q u v Y))))

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (D : RootAt q a b X)
    (L : OrderAt p a b X l) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧ SignRule p q l k u v X := by
  obtain ⟨u,v,n,A,B,C,H,N,G,U,F,d,r,DP,RP,V⟩ := LaurentDeflatedContinuity0135.atRoot p q l k Q AB D L K
  have O := SignedOrderCore.weak B
  have inc (x : Value) (J : InWindow x u v) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have E (f : Row) := NamedRootWindow2230.root_iff f a b u v X inc (SignedOrderCore.weak AB) O D.1 H
  have L' : OrderAt p u v X l := ⟨fun i I => (E _).mp (L.1 i I),fun J => L.2 ((E _).mpr J)⟩
  have K' : OrderAt q u v X k := ⟨fun i I => (E _).mp (K.1 i I),fun J => K.2 ((E _).mpr J)⟩
  obtain ⟨g,GP,Guard⟩ := CompletedTwoMargin0125.completed q k O H K' N G
  let t := max r g
  have T : 0<t := Int.lt_of_lt_of_le RP (Int.le_max_left ..)
  have Prep (Y : Family) (HY : Center u v Y) (CY : Close t X Y) (AP : Apart X Y) :=
    CompletedSampleMargin0030.ofTailAway q (Guard Y HY (clip GP (Int.le_max_right ..) CY) AP)
  have N2 := Int.mul_pos (positive 1) N
  have Exact (Y : Family) (HY : Center u v Y) (CY : Close t X Y) (AP : Apart X Y) :=
    CompletedJointCorrection0135.completed p q l k O H HY L' K' AP (Prep Y HY CY AP) N2
      ⟨0,fun _ ⟨_,_,x,y,WX,WY,_,_,E⟩ => E ▸ U x y WX WY⟩
  have DP4 := Int.mul_pos (positive 1) (Int.mul_pos (positive 1) DP)
  have Parity (Y : Family) (HY : Center u v Y) (CY : Close t X Y) (AP : Apart X Y) :=
    LaurentNetParity0135.sides p q l k O H HY (NetParityLate0145.fixedCutoff p q l k H HY AP (Prep Y HY CY AP))
  refine ⟨u,v,A,B,C,H,d,t,DP,T,?_⟩
  rcases V with ⟨P,PV⟩|⟨N,NV⟩
  · refine .inl ⟨P,fun Y HY CY => ?_⟩
    have PS (AP : Apart X Y) : Positive (scaled p q l k u v X Y) := by
      obtain ⟨_,S,A⟩ := Exact Y HY CY AP
      obtain ⟨i,I⟩ := (LaurentDeflatedContinuity0135.carrySign S
        (NamedContinuity.close_of_agree A DP4)).1 (PV Y HY (clip RP (Int.le_max_left ..) CY))
      exact ⟨i,fun z Z => SignedOrderCore.reflectPos DP4 (Int.lt_of_lt_of_le z.pos (I z Z))⟩
    constructor
    · rintro ⟨s,S⟩
      exact ((Parity Y HY CY ⟨s,.inl S⟩).1 ⟨s,S⟩).1 (PS ⟨s,.inl S⟩)
    · rintro ⟨s,S⟩
      have H := (Parity Y HY CY ⟨s,.inr S⟩).2 ⟨s,S⟩
      exact ⟨fun j J => (H.1 j J).1 (PS ⟨s,.inr S⟩),fun j J => (H.2 j J).1 (PS ⟨s,.inr S⟩)⟩
  · refine .inr ⟨N,fun Y HY CY => ?_⟩
    have NS (AP : Apart X Y) : Negative (scaled p q l k u v X Y) := by
      obtain ⟨_,S,A⟩ := Exact Y HY CY AP
      obtain ⟨i,I⟩ := (LaurentDeflatedContinuity0135.carrySign S
        (NamedContinuity.close_of_agree A DP4)).2 (NV Y HY (clip RP (Int.le_max_left ..) CY))
      exact ⟨i,fun z Z => (by simpa only [Int.neg_neg,Int.neg_zero] using Int.neg_lt_neg (SignedOrderCore.reflectPos DP4 (Int.lt_of_lt_of_le z.pos (I z Z))))⟩
    constructor
    · rintro ⟨s,S⟩
      exact ((Parity Y HY CY ⟨s,.inl S⟩).1 ⟨s,S⟩).2 (NS ⟨s,.inl S⟩)
    · rintro ⟨s,S⟩
      have H := (Parity Y HY CY ⟨s,.inr S⟩).2 ⟨s,S⟩
      exact ⟨fun j J => (H.1 j J).2 (NS ⟨s,.inr S⟩),fun j J => (H.2 j J).2 (NS ⟨s,.inr S⟩)⟩

theorem fromRoot (p q : Row) (P : IntegerPseudoEuclid.Live p.num)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : RootAt q a b X) :
    ∃ l k u v, OrderAt p a b X l ∧ OrderAt q a b X k ∧
      WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧ SignRule p q l k u v X := by
  obtain ⟨l,L,_,_,_⟩ := NumeratorOrderCatalog0130.classified p q P Q (SignedOrderCore.weak AB) D
  obtain ⟨k,K,_,_,_⟩ := NumeratorOrderCatalog0130.classified q q Q Q (SignedOrderCore.weak AB) D
  obtain ⟨u,v,A,B,C,H,R⟩ := atRoot p q l k Q AB D L K
  exact ⟨l,k,u,v,L,K,A,B,C,H,R⟩
#print axioms atRoot
#print axioms fromRoot
end CoefficientPole.LaurentOriginalSign0145
