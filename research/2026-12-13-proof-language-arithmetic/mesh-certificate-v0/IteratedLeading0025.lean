import SynchronizedTerminal0025
import FixedPoleReading0025
set_option autoImplicit false
namespace CoefficientPole.IteratedLeading0025
open ModulusZone (Value)
open MovingWindow (Near)
open MasonGeneralRationalABC (Row)
open RelationalTail (Late Family Supply Cauchy)
open NamedGraph (constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open MasonGuardRational (read)
open SymbolicLeadingReceipt0000 (stockSlot)
local notation "Raw" => ReducedCompletionAgreement2330.raw
local notation "Fixed" => FixedPoleReading0025.name

/-- A genuine iterated comparison of names: each fixed endpoint gives a
    supplied Cauchy name; their eventual readings approach the leading
    name uniformly in the outer cutoff, with endpoint-dependent inner
    cutoffs. Neither name is required to have a rational representative. -/
theorem iterated (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : CutAudit.lt a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (Q : IntegerPseudoEuclid.Live q.num)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ReducedPoleGrowth2330.PuncturedInputSupply q a b X ∧
    (∀ y, (read q y).v≠0 → Supply (Fixed p q k y a b X) ∧ Cauchy (Fixed p q k y a b X)) ∧
    ∀ j : Int, 0<j → ∃ m vStage : Nat, ∀ y, InWindow y a b →
      Close (Int.ofNat m+1) X (constant y) → (read q y).v≠0 → ∃ inner : Nat,
      ∀ u v, Late (Fixed p q k y a b X) inner u → Late (Raw p (stockSlot q k) a b X) vStage v → Near j u v := by
  refine ⟨ActualQuotientSingularity2330.inputSupply q Q O H.1,
    fun y D => (FixedPoleReading0025.complete p q k y D (weak O) H.1).2,?_⟩
  intro j J
  obtain ⟨m,vStage,T⟩ := SynchronizedTerminal0025.terminal p q k N (weak O) H K G j J
  refine ⟨m,vStage,fun y WY CY D => ?_⟩
  obtain ⟨t,P,S⟩ := T y WY CY D
  obtain ⟨inner,E⟩ := oneRep P
  change t = Int.ofNat inner+1 at E
  refine ⟨inner,?_⟩
  rintro _ v ⟨s,I,x,WX,CX,rfl⟩ V
  exact S x v WX (NamedContinuity.clip P (by rw [E]; exact Int.add_le_add_right (Int.ofNat_le.mpr I) _) CX) V

#print axioms iterated
end CoefficientPole.IteratedLeading0025
