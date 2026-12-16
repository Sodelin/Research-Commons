import NormalizedRatioTransport0015
import NamedLeadingTail0015
set_option autoImplicit false
namespace CoefficientPole.ApproximatePoleCompletion0015
open ModulusZone (Value)
open RelationalTail (Family Supply Late Cauchy lower_cutoff)
open MovingWindow (Near)
open NamedGraph (Agree)
open SignedOrderCore (mulPos positive)
open MasonGeneralRationalABC (Row)
open FiniteIntervalBounds (Bounded)

def TracksNear (U V : Family) : Prop :=
  ∀ k : Int, 0<k → ∀ n : Nat, ∃ i : Nat, ∀ u, Late U i u →
    ∃ v, Late V n v ∧ Near k u v

theorem agrees {U V : Family} (C : Cauchy V) (A : TracksNear U V) : Agree U V := by
  constructor
  · intro k K
    have P := mulPos (positive 1) K
    obtain ⟨n,N⟩ := C _ P
    obtain ⟨i,I⟩ := A _ P n
    refine ⟨i+n,?_⟩
    intro u v U V E
    obtain ⟨w,W,H⟩ := I u (lower_cutoff (Nat.le_add_right _ _) U)
    exact (RelationalTail.split E w).elim (N _ _ W (lower_cutoff (Nat.le_add_left _ _) V)) H.2
  · intro k K
    have P := mulPos (positive 1) K
    obtain ⟨n,N⟩ := C _ P
    obtain ⟨i,I⟩ := A _ P n
    refine ⟨i+n,?_⟩
    intro v u V U E
    obtain ⟨w,W,H⟩ := I u (lower_cutoff (Nat.le_add_right _ _) U)
    exact (RelationalTail.split E w).elim H.1 (N _ _ (lower_cutoff (Nat.le_add_left _ _) V) W)

theorem routes (p q : Row) (k : Nat) {a b : Value} {X U : Family}
    {n : Int} (P : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (SymbolicLeadingReceipt0000.stockSlot q k) a b n)
    (O : WindowSlope.le a b) (H : NamedContinuity.Center a b X)
    (A : TracksNear U (NamedBridge0005.joint a b (NamedLeadingBivariate0010.leading p q k) X)) :
    Agree U (ReducedCompletionAgreement2330.raw p (SymbolicLeadingReceipt0000.stockSlot q k) a b X) := by
  have ⟨S,C,B⟩ := NamedLeadingTail0015.completion p q k P G O H
    (fun _ _ J => J)
  exact NamedGraph.trans S (agrees C A) B

/-- A supplied tracked family certifies a genuine Cauchy completion, not
    merely agreement of an empty predicate. -/
theorem suppliedRoutes (p q : Row) (k : Nat) {a b : Value} {X U : Family}
    {n : Int} (P : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (SymbolicLeadingReceipt0000.stockSlot q k) a b n)
    (O : WindowSlope.le a b) (H : NamedContinuity.Center a b X) (S : Supply U)
    (A : TracksNear U (NamedBridge0005.joint a b (NamedLeadingBivariate0010.leading p q k) X)) :
    let V := ReducedCompletionAgreement2330.raw p (SymbolicLeadingReceipt0000.stockSlot q k) a b X
    Supply U ∧ Cauchy U ∧ Agree U V := by
  have E := routes p q k P G O H A
  have T := NamedQuotient.supply O H (QuotientPacket.val (MasonGuardPacket.coefficients p)
    (MasonGuardPacket.coefficients (SymbolicLeadingReceipt0000.stockSlot q k)))
  exact ⟨S,(NamedGraph.trans T E ⟨E.2,E.1⟩).1,E⟩

#print axioms suppliedRoutes
#print axioms agrees
#print axioms routes
end CoefficientPole.ApproximatePoleCompletion0015
