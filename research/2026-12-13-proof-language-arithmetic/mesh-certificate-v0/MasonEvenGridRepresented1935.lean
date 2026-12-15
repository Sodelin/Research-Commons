import MasonEvenGridFixture1935
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
namespace CoefficientPole.MasonEvenGridRepresented
open MasonEvenGridFixture (B Q grid)
open MovingWindow (atom)
open MasonGridRoot (BoundedRoot supportForm)
open MasonGuardRational (read)

theorem represented : BoundedRoot (atom 1) (atom 2) (read Q) := by
  have H := MasonGridRoot.decreasing (MasonGridRoot.supportSafe B (atom 1) (atom 2))
    (StepMesh.ordered grid) (by decide : 0 ≤ (RationalProgram.eval (supportForm B) (atom 1)).v)
    (by decide : (RationalProgram.eval (supportForm B) (atom 2)).v ≤ 0)
  obtain ⟨F,C,W,Z⟩ := H
  exact ⟨F,C,W,(MasonRepresentedZero.sameCut B ⟨0,W⟩).mp (MasonGridRoot.recodeZero (MasonGridRoot.supportRecode B) Z)⟩

#print axioms represented
end CoefficientPole.MasonEvenGridRepresented
