import SymbolicShift0000
set_option autoImplicit false
namespace CoefficientPole.SymbolicLeadingReceipt0000
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy)
open MasonGeneralRationalABC (Row)
open MasonGuardBezout (intRow)
open NamedRootUniquenessInterface2225 (RootAt)
open NamedContinuity (Center)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicShift0000 (slot atNamedRoot)
open BernsteinLocalMargin2140 (NamedAway)

theorem firstAwayOfReference (p t : Row) (k : Nat) (T : IntegerPseudoEuclid.Live t.num)
    {a b : Value} (O : WindowSlope.le a b) {X : Family} (R : RootAt t a b X)
    (K : OrderAt p a b X k) : NamedMultiplicity2315.TailAway (intRow (slot p.num k)) a b X := by
  rcases OriginalRootReduction2340.classifyAtOriginal
    (OriginalRootReduction2340.basisFromLive t T) (intRow (slot p.num k)) O R with H|H
  · exact ((atNamedRoot p k K).2 H).elim
  · exact H

theorem firstAway (p : Row) (k : Nat) (P : IntegerPseudoEuclid.Live p.num)
    {a b : Value} (O : WindowSlope.le a b) {X : Family} (K : OrderAt p a b X (k+1)) :
    NamedMultiplicity2315.TailAway (intRow (slot p.num (k+1))) a b X :=
  firstAwayOfReference p p (k+1) P O (K.1 0 (Nat.zero_lt_succ _)) K


/-- Preserve the rational denominator stock, not just the zero class. -/
def stockSlot (p : Row) (k : Nat) : Row := ⟨slot p.num k,p.den,p.live⟩

theorem stockedAway (p t : Row) (k : Nat) (T : IntegerPseudoEuclid.Live t.num)
    {a b : Value} (O : WindowSlope.le a b) {X : Family} (R : RootAt t a b X)
    (K : OrderAt p a b X k) : NamedMultiplicity2315.TailAway (stockSlot p k) a b X :=
  ResidualNumeratorApart2330.stockTail _ (firstAwayOfReference p t k T O R K)

/-- Constructs the candidate leading coefficient as a genuine supplied Cauchy
    name N(alpha)/c_k(alpha). No rational representative for alpha is used.
    This does not identify it with a punctured normalized quotient limit. -/
theorem model (p q t : Row) (k : Nat) (T : IntegerPseudoEuclid.Live t.num)
    {a b : Value} (O : WindowSlope.le a b) {X : Family} (R : RootAt t a b X)
    (K : OrderAt q a b X k) :
    ∃ u v z, WindowSlope.le a u ∧ WindowSlope.le u v ∧ WindowSlope.le v b ∧
      (CutAudit.lt a b → CutAudit.lt u v) ∧ Center u v X ∧
      0<z ∧ NamedAway (stockSlot q k) u v z ∧
      Supply (ReducedCompletionAgreement2330.raw p (stockSlot q k) u v X) ∧
      Cauchy (ReducedCompletionAgreement2330.raw p (stockSlot q k) u v X) := by
  obtain ⟨u,v,z,AU,UV,VB,S,C,_,Z,G⟩ := RemovableLocalGuard2335.localCaptured
    (stockSlot q k) O R.1 (stockedAway q t k T O R K)
  obtain ⟨A,B,_,_⟩ := NamedQuotient.completion (MasonGuardPacket.coefficients p)
    (MasonGuardPacket.coefficients (stockSlot q k)) UV Z
    (BernsteinNamedFTC2145.transfer Z G) C
  exact ⟨u,v,z,AU,UV,VB,S,C,Z,G,A,B⟩

#print axioms model
end CoefficientPole.SymbolicLeadingReceipt0000
