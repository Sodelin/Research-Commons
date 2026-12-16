import IntrinsicDirectedAnchor
set_option autoImplicit false

namespace IntegralCocycleLog0335
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point)
open RelationalTail (Supply)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic)
open PiecewiseMesh (pair)

/-- Fixed local integral data suffice: after scale transport is proved, the
    multiplication law is a seam identity. No orientation of the endpoints
    or auxiliary function on the completed points is required. -/
theorem anchorMultiply {a b : Value} {G : Graph} {O X Y Z : Point}
    (hg : Integrates G a b) (ho : Inside a b O) (hx : Inside a b X)
    (hy : Inside a b Y) (hz : Inside a b Z)
    (scale : Agree (intrinsic G ho hy) (intrinsic G hx hz)) :
    Agree (pair (intrinsic G ho hx) (intrinsic G ho hy)) (intrinsic G ho hz) := by
  have ready {U V : Point} (hu : Inside a b U) (hv : Inside a b V) :
      Supply (intrinsic G hu hv) :=
    (IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left a)
      (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left a) _) hg hu hv).1
  have p := DirectedWindowCalculus.pair_agree
    (show Agree (intrinsic G ho hx) (intrinsic G ho hx) from
      let H := (IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left a)
        (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left a) _) hg ho hx).2
      ⟨H,H⟩) scale
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨ready ho hx,ready hx hz⟩) p
    (IntrinsicDirectedAnchor.intrinsic_cocycle hg ho hx hz)

#print axioms anchorMultiply
end IntegralCocycleLog0335
