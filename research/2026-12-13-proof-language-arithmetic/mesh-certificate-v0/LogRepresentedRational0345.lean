import RepresentedLogBracket0340
set_option autoImplicit false
namespace CoefficientPole.LogRepresentedRational0345
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (rat)
open ClosureTag (Inside)
open WindowSlope (le)
open NamedGraph (Agree)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open RealWindow (readings)
open LogPositivity0335 (interval)
open DirectedWindowCalculus (Orientation)

theorem anchor {l u v x : Value} (L : 0<l.v) (LU : lt l u)
    (HV : Inside l u (rat v)) (HX : Inside l u (rat x))
    (LV : le l v) (VX : lt v x) (XU : le x u) :
    Agree (interval v x) (intrinsic graph HV HX) := by
  have H := integrable L LU
  have S := IntrinsicNamedAddition.rational_span LV VX XU
  have E := (IntrinsicNamedAddition.restrict H LV VX XU).2
  have O := PaddedAnchorChart.directed_read (anchor_left l) H HV HX (Orientation.forward S)
  have R := (WindowRate.restriction H.1 H.2 S).1
  exact NamedGraph.trans R E ⟨O.2,O.1⟩

#print axioms anchor
end CoefficientPole.LogRepresentedRational0345
