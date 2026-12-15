import ActualQuotientSingularity2330
set_option autoImplicit false
namespace CoefficientPole.LocalizedQuotientExtension2335
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open MasonGuardRational (read)
open RelationalTail (Family Supply Late Cauchy lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open ReducedCompletionAgreement2330 (punctured reduced)
open RationalReduction2325 (residualNum residualDen)
open QuotientPacket (val)
open AdjacentSplice (Same)

def Captures (a b c d : Value) (X : Family) : Prop :=
  ∃ n : Nat, ∀ j, n≤j → ∀ x, PoleFixture.In a b x →
    MetricChart.Close ((j:Int)+1) X (constant x) → PoleFixture.In c d x

theorem originalLifts {p q : Row} (R : RationalReduction2325.Result p q)
    {a b c d : Value} {X : Family} {i n : Nat}
    (H : ∀ j, n≤j → ∀ x, PoleFixture.In a b x →
      MetricChart.Close ((j:Int)+1) X (constant x) → PoleFixture.In c d x)
    {u : Value} (L : Late (punctured p q a b X) (i+n) u) :
    ∃ v, Late (reduced R c d X) i v ∧ Same u v := by
  obtain ⟨j,J,x,W,C,N,rfl⟩ := L
  have A := H j (Nat.le_trans (Nat.le_add_left _ _) J) x W C
  exact ⟨_,⟨j,Nat.le_trans (Nat.le_add_right _ _) J,x,A,C,rfl⟩,
    RationalCancellationRead2330.packetAgreement R x N⟩

/-- Compare all late original-domain readings in the full window to a
    reduced completion on a guard-certified local window. There is no
    reduced-denominator guard on the larger interval. -/
theorem localized {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num)
    {a b c d : Value} (AB : CutAudit.lt a b) {X : Family}
    (C : Center a b X) (W : Center c d X)
    (capture : Captures a b c d X) {k : Int} (K : 0<k)
    (G : BernsteinLocalMargin2140.NamedAway (residualDen R) c d k) :
    Supply (punctured p q a b X) ∧
      Agree (punctured p q a b X) (reduced R c d X) := by
  obtain ⟨n,H⟩ := capture
  have CF : Cauchy (reduced R c d X) := NamedQuotient.cauchy
    (NamedQuotient.control (coefficients (residualNum R)) (coefficients (residualDen R))
      K (BernsteinNamedFTC2145.transfer K G)) W.1
  refine ⟨ActualQuotientSingularity2330.originalSupply p q Q AB C,?_⟩
  constructor
  · intro j J
    obtain ⟨i,T⟩ := CF j J
    refine ⟨i+n,?_⟩
    intro x y A B E
    obtain ⟨z,Z,S⟩ := originalLifts R H A
    exact T z y Z (lower_cutoff (Nat.le_add_right _ _) B) (GaugeReplay.carrySep rfl S E)
  · intro j J
    obtain ⟨i,T⟩ := CF j J
    refine ⟨i+n,?_⟩
    intro x y A B E
    obtain ⟨z,Z,S⟩ := originalLifts R H B
    exact T x z (lower_cutoff (Nat.le_add_right _ _) A) Z (GaugeReplay.carrySep S rfl E)

theorem apartFromLocalGuard (q : Row) {a b c d : Value}
    {X : Family} (capture : Captures a b c d X) {k : Int} (K : 0<k)
    (G : BernsteinLocalMargin2140.NamedAway q c d k) :
    NamedMultiplicity2315.TailAway q a b X := by
  obtain ⟨n,H⟩ := capture
  refine ⟨k,K,n,?_⟩
  rintro _ ⟨j,J,x,W,C,rfl⟩
  exact (BernsteinLocalMargin2140.named_away_iff q c d k).mp G x (H j J x W C)

#print axioms apartFromLocalGuard
#print axioms originalLifts
#print axioms localized
end CoefficientPole.LocalizedQuotientExtension2335
