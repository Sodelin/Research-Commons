import NamedSynchronizedLeading0020
set_option autoImplicit false
namespace CoefficientPole.SynchronizedNameInvariant0025
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open NamedGraph (Agree)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedRootUniquenessInterface2225 (RootAt)

theorem rawNameInvariant (p q : Row) {a b : Value} {X Y : Family}
    {n : Int} (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway q a b n)
    (AB : WindowSlope.le a b) (CX : Center a b X) (CY : Center a b Y) (E : Agree X Y) :
    Agree (ReducedCompletionAgreement2330.raw p q a b X)
      (ReducedCompletionAgreement2330.raw p q a b Y) := by
  have H := BernsteinNamedFTC2145.transfer N G
  obtain ⟨_,_,_,U⟩ := NamedQuotient.completion (coefficients p) (coefficients q) AB N H CX
  obtain ⟨_,_,V,_⟩ := NamedQuotient.completion (coefficients p) (coefficients q) AB N H CY
  exact U Y _ CY V E

/-- Neither selection of a sequence of rational pairs nor a
    canonical encoding of the center is needed for the leading readout. -/
theorem invariant (p q : Row) (k : Nat) {a b : Value} {X Y : Family}
    {n : Int} (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (AB : CutAudit.lt a b) (DX : RootAt q a b X) (DY : RootAt q a b Y)
    (Q : IntegerPseudoEuclid.Live q.num)
    (RX : SynchronizedRelative0020.FixedResidual q k a b X)
    (RY : SynchronizedRelative0020.FixedResidual q k a b Y) (E : Agree X Y) :
    Agree (NamedSynchronized0020.family p q k a b X)
      (NamedSynchronized0020.family p q k a b Y) := by
  obtain ⟨_,_,AX⟩ := SynchronizedRelative0020.completion p q k N G AB DX Q RX
  obtain ⟨_,_,AY⟩ := SynchronizedRelative0020.completion p q k N G AB DY Q RY
  let s := stockSlot q k
  have H := BernsteinNamedFTC2145.transfer N G
  have W := SignedOrderCore.weak AB
  have S := NamedQuotient.supply W DX.1 (QuotientPacket.val (coefficients p) (coefficients s))
  have T := NamedQuotient.supply W DY.1 (QuotientPacket.val (coefficients p) (coefficients s))
  have B := rawNameInvariant p s N G W DX.1 DY.1 E
  exact NamedGraph.trans T (NamedGraph.trans S AX B) ⟨AY.2,AY.1⟩

theorem atOrderedRoot (p q : Row) (k : Nat) {a b : Value} {X Y : Family}
    {n : Int} (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (AB : CutAudit.lt a b) (DX : RootAt q a b X) (DY : RootAt q a b Y)
    (Q : IntegerPseudoEuclid.Live q.num)
    (KX : IntrinsicRootOrder2320.OrderAt q a b X k)
    (KY : IntrinsicRootOrder2320.OrderAt q a b Y k) (E : Agree X Y) :
    Agree (NamedSynchronized0020.family p q k a b X)
      (NamedSynchronized0020.family p q k a b Y) :=
  invariant p q k N G AB DX DY Q (NamedSynchronizedLeading0020.fixed q k KX)
    (NamedSynchronizedLeading0020.fixed q k KY) E

#print axioms atOrderedRoot
#print axioms rawNameInvariant
#print axioms invariant
end CoefficientPole.SynchronizedNameInvariant0025
