import LogInverseGlobalTests0340
import LogSmallBracket0340
set_option autoImplicit false
namespace CoefficientPole.LogInverseIdentification0340
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open WindowOscillation (InWindow)
open CutHost (Point less rat)
open LogInverseCut0340 (below above InteriorRound inverse)
open LogInverseLocated0340 (interior)

theorem fromBelow (R : InteriorRound) {x : Value} (X : lt (atom 1) x) :
    less (rat x) (inverse interior R) ↔ below x :=
  CutHost.left.trans (LogInverseGlobalTests0340.allPositiveL X)

theorem fromAbove (R : InteriorRound) {x : Value} (X : lt (atom 1) x) :
    less (inverse interior R) (rat x) ↔ above x :=
  CutHost.right.trans (LogInverseGlobalTests0340.allPositiveU X)

theorem twoThree (R : InteriorRound) :
    less (rat (atom 2)) (inverse interior R) ∧ less (inverse interior R) (rat (atom 3)) :=
  ⟨(fromBelow R (by decide : lt (atom 1) (atom 2))).mpr LogSmallBracket0340.two,
    (fromAbove R (by decide : lt (atom 1) (atom 3))).mpr LogSmallBracket0340.three⟩

/-- The inverse height-one point is uniquely specified by its real order
    tests against rationals >1; no comparison equality decision is needed. -/
theorem unique (R : InteriorRound) (Y : Point)
    (L : ∀ x, lt (atom 1) x → (less (rat x) Y ↔ below x))
    (U : ∀ x, lt (atom 1) x → (less Y (rat x) ↔ above x)) :
    CutHost.Same (inverse interior R) Y := by
  let X := inverse interior R
  have X2 : X.L (atom 2) := CutHost.left.mp (twoThree R).1
  have Y2 : Y.L (atom 2) := CutHost.left.mp ((L (atom 2) (by decide)).mpr LogSmallBracket0340.two)
  have H {V : Point} {p : Value} (M : V.L (atom 2)) (P : V.U p) : lt (atom 1) p := by
    have D := CutAudit.separated V.core M P
    exact TubePatch.smaller (by decide : lt (atom 1) (atom 2)) (SignedOrderCore.weak D)
  apply CutHost.tight
  · rintro ⟨p,P,Q⟩
    have D := H X2 P
    have E := (fromAbove R D).mp (CutHost.right.mpr P)
    have F := (L p D).mp (CutHost.left.mpr Q)
    have ⟨S,C⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) D
    exact (MetricChart.core S C).apart _ E F
  · rintro ⟨p,P,Q⟩
    have D := H Y2 P
    have E := (U p D).mp (CutHost.right.mpr P)
    have F := (fromBelow R D).mp (CutHost.left.mpr Q)
    have ⟨S,C⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) D
    exact (MetricChart.core S C).apart _ E F

#print axioms fromBelow
#print axioms fromAbove
#print axioms twoThree
#print axioms unique
end CoefficientPole.LogInverseIdentification0340
