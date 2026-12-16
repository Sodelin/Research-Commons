import LogReciprocity0350
import LogRepresentedRational0345
import LogSeamCuts0345
set_option autoImplicit false
namespace CoefficientPole.SignedLogRepresented0350
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (rat)
open ClosureTag (Inside)
open WindowSlope (le)
open MovingWindow (atom)
open NamedGraph (Agree)
open AdjacentSplice (Same)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open LogReciprocity0350 (log)

theorem rationalSame {x y : Value} (H : Same x y) : CutHost.Same (rat x) (rat y) :=
  fun _ => ⟨⟨GaugeReplay.carryLt rfl H,GaugeReplay.carryLt rfl H.symm⟩,
    ⟨GaugeReplay.carryLt H rfl,GaugeReplay.carryLt H.symm rfl⟩⟩

/-- The sign of a rational endpoint is not a condition on the represented
    chart. The same padded primitive handles both directions and zero. -/
theorem agrees {a b x : Value} (A : 0<a.v) (AB : lt a b)
    (A1 : le a (atom 1)) (B1 : le (atom 1) b) (AX : le a x) (XB : le x b)
    (O : Inside a b (rat (atom 1))) (X : Inside a b (rat x)) :
    Agree (log x) (intrinsic graph O X) := by
  by_cases P : lt (atom 1) x
  · rw [LogReciprocity0350.above P]
    exact LogRepresentedRational0345.anchor A AB O X A1 P XB
  by_cases Q : lt x (atom 1)
  · rw [LogReciprocity0350.below Q]
    have I := integrable A AB
    have H := LogRepresentedRational0345.anchor A AB X O AX Q B1
    have H' := OrientedCompletedIncrement0225.reverseAgree H
    have E := IntrinsicDirectedAnchor.intrinsic_reflection I X O
    exact NamedGraph.trans (OrientedCut.supply (LogSeamCuts0345.ready I X O).1) H' ⟨E.2,E.1⟩
  have E : Same x (atom 1) := Int.le_antisymm (Int.le_of_not_gt P) (Int.le_of_not_gt Q)
  rw [LogReciprocity0350.one E]
  have R := PaddedAnchorChart.directed_read (anchor_left a) (integrable A AB) O X
    (DirectedWindowCalculus.Orientation.equal (rationalSame E.symm))
  exact ⟨R.2,R.1⟩

theorem zero {a b : Value} (A : 0<a.v) (AB : lt a b) (L : le a (atom 1)) (U : le (atom 1) b)
    (O : Inside a b (rat (atom 1))) :
    Agree (intrinsic graph O O) (NamedGraph.constant (atom 0)) := by
  have E := agrees A AB L U L U O O
  rw [LogReciprocity0350.one rfl] at E
  exact ⟨E.2,E.1⟩

#print axioms rationalSame
#print axioms agrees
#print axioms zero
end CoefficientPole.SignedLogRepresented0350

