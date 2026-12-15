import MasonGridRoot1935
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
namespace CoefficientPole.MasonEvenGridFixture
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis compute)

def Q : Row := ⟨[4,0,-4,0,1],1,by decide⟩
def B : Basis Q.num := (compute Q.num).get (by decide)
def grid : StepMesh.Grid 0 (atom 1) (atom 2) :=
  .leaf (by decide) (by unfold RelationalTail.Sep; decide)

theorem event : GeneratedGridSigns.leafEvent (MasonGridRoot.supportForm B) grid :=
  .inr (.inr (.inr ⟨by decide,by decide⟩))

theorem representedOrExact :
    (∃ x, WindowOscillation.InWindow x (atom 1) (atom 2) ∧
      (MasonGuardRational.read Q x).v=0) ∨
    MasonGridRoot.BoundedRoot (atom 1) (atom 2) (MasonGuardRational.read Q) :=
  MasonGridRoot.actual B grid event

#print axioms event
#print axioms representedOrExact
end CoefficientPole.MasonEvenGridFixture
