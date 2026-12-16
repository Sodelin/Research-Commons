import EulerRepresentedValue0345
import ReciprocalScale0335
set_option autoImplicit false
namespace CoefficientPole.EulerScaleInvariance0345
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open CutHost (rat)
open NamedGraph (Agree constant)
open RelationalTail (Supply)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open EulerRepresentedValue0345 (origin eInside logE)

private theorem A : 0<(atom 1).v := by decide
private theorem AB : lt (atom 1) (atom 8) := by decide

/-- The same exactly-one integral is recovered on any positive rational
    rescaling of the anchor and of e, including the completed endpoint. -/
theorem scale (c : Value) (C : 0<c.v) :
    let U := (AffineOrderIsomorphism.inside_pos (r:=atom 0) (atom 1) (atom 8) (rat (atom 1)) C).mpr origin
    let V := (AffineOrderIsomorphism.inside_pos (r:=atom 0) (atom 1) (atom 8) DeductiveEuler0340.e C).mpr eInside
    Agree (intrinsic graph U V) (constant (atom 1)) := by
  dsimp only
  have E := ReciprocalScale0335.intrinsic c C A AB origin eInside
  have F := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable A AB) origin eInside
  exact NamedGraph.trans F.1 ⟨E.2,E.1⟩ logE

#print axioms scale
end CoefficientPole.EulerScaleInvariance0345
