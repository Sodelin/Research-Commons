import NonzeroLeadingPole0040
set_option autoImplicit false
namespace CoefficientPole.NearbySignedLeading0040
open ModulusZone (Value)
open RelationalTail (Family Late Supply lower_cutoff)
open MetricChart (Close)
open NamedContinuity (Center)
open MasonGeneralRationalABC (Row)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedBivariatePolynomial0030 (evaluate)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open SignedOrderCore PairArithmetic
local notation "Stock" => ReducedCompletionAgreement2330.raw
local notation "Raw" => NamedSynchronized0020.normalized

private theorem reserve {x y : Value} {d : Int} (A : x.d ≤ d*x.v)
    (E : ¬RelationalTail.Sep (2*d) y x) : y.d ≤ (2*d)*y.v := by
  apply order
  intro u
  have AA := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt y.pos)
  have P := Int.mul_le_mul_of_nonneg_left AA (show (0:Int)≤2 by decide)
  have Q := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt u) (Int.le_of_lt x.pos)
  rw [show 2*((d*x.v)*y.d)=(2*d)*(x.v*y.d) by ac_rfl] at P
  rw [Int.mul_assoc (2*d) y.v x.d,Int.mul_comm y.d x.d] at Q
  apply E
  unfold RelationalTail.Sep
  rw [Int.mul_comm y.d x.d,Int.mul_sub]
  omega

theorem positive {F G : Family} {d : Int}
    (S : Supply G) (A : PositiveTail d G) (C : Close (2*d) F G) : PositiveTail (2*d) F := by
  obtain ⟨i,I⟩ := A
  obtain ⟨j,J⟩ := C
  obtain ⟨v,V⟩ := S (i+j)
  exact ⟨j,fun u U => reserve (I v (lower_cutoff (Nat.le_add_right ..) V))
    (J u v U (lower_cutoff (Nat.le_add_left ..) V)).1⟩

theorem negative {F G : Family} {d : Int}
    (S : Supply G) (A : NegativeTail d G) (C : Close (2*d) F G) : NegativeTail (2*d) F := by
  obtain ⟨i,I⟩ := A
  obtain ⟨j,J⟩ := C
  obtain ⟨v,V⟩ := S (i+j)
  refine ⟨j,fun u U => ?_⟩
  exact reserve (x:=OrientedCut.neg v) (y:=OrientedCut.neg u) (I v (lower_cutoff (Nat.le_add_right ..) V))
    (fun E => (J u v U (lower_cutoff (Nat.le_add_left ..) V)).2 (OrientedCut.reflected.mp E))

theorem nearby (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (P : NamedMultiplicity2315.TailAway p a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ d m : Int, 0<d ∧ 0<m ∧
      ((∀ Y, Center a b Y → Close m X Y → CompletedPuncturedOuter0030.SampleAway q a b Y →
        PositiveTail d (evaluate a b (Raw p q k) X Y)) ∨
       (∀ Y, Center a b Y → Close m X Y → CompletedPuncturedOuter0030.SampleAway q a b Y →
        NegativeTail d (evaluate a b (Raw p q k) X Y))) := by
  obtain ⟨d,D,A⟩ := NonzeroLeadingPole0040.stockSign p q k N O H.1 P G
  have DD := mulPos (SignedOrderCore.positive 1) D
  obtain ⟨m,M,T⟩ := CompletedPuncturedOuter0030.outer p q k N O H K G (2*d) DD
  have S := NamedQuotient.supply O H.1 (QuotientPacket.val
    (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients (stockSlot q k)))
  refine ⟨2*d,m,DD,M,?_⟩
  rcases A with A|A
  · exact .inl (fun Y HY CY GY => positive S A (T Y HY CY GY).2)
  · exact .inr (fun Y HY CY GY => negative S A (T Y HY CY GY).2)
#print axioms nearby
end CoefficientPole.NearbySignedLeading0040
