import PlanePolygon
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore
open PolygonMesh (Path)
open MovingWindow (atom)
open SegmentFTC (along)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open RationalAnchor (At)

def pt (x y : Int) : Vector := (atom x,atom y)
-- Absolute parameter 0..4; counterclockwise through
-- (0,-1), (2,-1), (2,1), (0,1), (0,-1).
def circuit (s : Int) : Path (atom 0) (atom 4)
    (along (pt 0 (-1)) (pt 2 0) (atom 0))
    (along (pt 0 7) (pt 0 (-2)) (atom 4)) :=
  .join
    (.join
      (.edge (b:=atom 1) (refl _) (field s) (pt 0 (-1)) (pt 2 0))
      (.edge (b:=atom 2) (refl _) (field s) (pt 2 (-3)) (pt 0 2))
      (by unfold EqV AdjacentSplice.Same; decide))
    (.join
      (.edge (b:=atom 3) (refl _) (field s) (pt 6 1) (pt (-2) 0))
      (.edge (refl _) (field s) (pt 0 7) (pt 0 (-2)))
      (by unfold EqV AdjacentSplice.Same; decide))
    (by unfold EqV AdjacentSplice.Same; decide)

theorem circuitUses (s : Int) : Uses s (circuit s) :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem circuitPass : passes (circuit (-1))=true := by decide

theorem circuit_zero (i : Bool) :
    At (PolygonChord.sums (-1) i (circuit (-1))) (atom 0) :=
  closed_checked (circuitUses (-1)) circuitPass (by unfold EqV AdjacentSplice.Same; decide) i

#print axioms circuitUses
#print axioms circuitPass
#print axioms circuit_zero
end PlaneTaylor
