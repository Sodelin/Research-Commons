import PoleContour
set_option autoImplicit false
namespace PoleFixture
open ModulusZone (Value)
open SegmentFTC (along)
open PlanarAlgebra (EqV zero one)
open AdjacentSplice (Same)
open EndpointMotion (add)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic

theorem onAxis (x : Value) : EqV (along zero one x) (x,atom 0) := by
  constructor
  · rw [horizontal]
    exact rfl
  dsimp only [Same,along,one,zero,PlanarAlgebra.pack,RealLinear.mul,atom,add,AdjacentSplice.plus]
  rw [Int.mul_zero,zeroTimes,zeroTimes,Int.add_zero,zeroTimes,zeroTimes]

def ab23 : CutAudit.lt (atom 2) (atom 3) := by unfold CutAudit.lt;decide
def clear2 : Safe (atom 2) := by unfold Safe;decide

theorem sample23 (s : Int) :
    RationalAnchor.At (PolygonChord.sums s true (line ab23)) ⟨47,6,positive 5⟩ ∧
    RationalAnchor.At (PolygonChord.sums s false (line ab23)) (atom 0) := by
  have e : Same (add (H (atom 3)) (OrientedCut.neg (H (atom 2)))) ⟨47,6,positive 5⟩ := by
    unfold Same
    decide
  refine ⟨?_,imaginary ab23 clear2 s⟩
  intro t
  obtain ⟨l,u⟩ := real ab23 clear2 s t
  exact ⟨l.trans ⟨fun h => GaugeReplay.carryLt rfl e h,fun h => GaugeReplay.carryLt rfl e.symm h⟩,
    u.trans ⟨fun h => GaugeReplay.carryLt e rfl h,fun h => GaugeReplay.carryLt e.symm rfl h⟩⟩

#print axioms onAxis
#print axioms sample23
end PoleFixture
