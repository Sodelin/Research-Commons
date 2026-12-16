import CompletedPuncturedCauchy0030
set_option autoImplicit false
namespace CoefficientPole.CompletedSampleMargin0030
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Late Family lower_cutoff)
open NamedGraph (constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowOscillation (InWindow)
open MasonGuardRational (read)
open SignedOrderCore PairArithmetic
open FiniteQuotientModulus (Control horner)
open RationalProgram (Away)
open MasonGuardPacket (inverseStock)
open MovingWindow (Near)

theorem ofTailAway (q : Row) {a b : Value} {Y : Family}
    (A : NamedMultiplicity2315.TailAway q a b Y) :
    CompletedPuncturedOuter0030.SampleAway q a b Y := by
  obtain ⟨d,D,i,T⟩ := A
  exact ⟨d,D,i,fun y WY CY => T _ ⟨i,Nat.le_refl _,y,WY,CY,rfl⟩⟩
theorem iffTailAway (q : Row) {a b : Value} {Y : Family} :
    CompletedPuncturedOuter0030.SampleAway q a b Y ↔ NamedMultiplicity2315.TailAway q a b Y := by
  refine ⟨?_,ofTailAway q⟩
  rintro ⟨d,D,i,T⟩
  refine ⟨d,D,i,?_⟩
  rintro _ ⟨r,R,y,W,C,rfl⟩
  exact T y W (NamedContinuity.clip (positive i) (Int.add_le_add_right (Int.ofNat_le.mpr R) _) C)

#print axioms iffTailAway
#print axioms ofTailAway
end CoefficientPole.CompletedSampleMargin0030
