import ExpandingChartInverse
import RepresentedCubeRoot
import NamedMonotoneTransport1615
set_option autoImplicit false
namespace ExpandingChartInstances
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open CutHost (Point)
open ClosureTag (Inside)
open RelationalTail (Late)
open SquareTaggedTransport (sq square_le fine_four)
open CubicTiltFTC (cube)
open ExpandingChart (Chart forward inverse)
open Spike.Stack (transV)
variable {a b : Value} {X Y : Point} {f : Value→Value}

def square (h : LocalSquareSubstitution.Enclosed a b) :
    Chart sq a b :=
  ⟨weak h.2.1,4,⟨(by decide),
    fun x y l p _=>square_le (transV h.1 l) p,
    fun x y l p _=>StrictSquareWindow.strictly_increasing (by
      have d := transV h.1 l
      change 1*x.d≤x.v*1 at d
      rw [Int.one_mul,timesComm x.v 1,Int.one_mul] at d
      exact tri x.pos d) p,
    fun _ _ _ hj _ p r=>fine_four hj p
      (transV (weak p) (transV r h.2.2)) (transV r h.2.2)⟩,
    fun _ _ _ hj l _ p=>RepresentedSquarePoint.noncontract hj (transV h.1 l)
      (transV (transV h.1 l) (weak (RelationalTail.pos hj p))) p⟩

def cubic (h : LocalSquareSubstitution.Enclosed a b) :
    Chart cube a b :=
  ⟨weak h.2.1,12,MonotoneMeshBudget.cube h,
    fun _ _ _ hj l _ p=>RepresentedCubePoint.noncontract hj (transV h.1 l)
      (transV (transV h.1 l) (weak (RelationalTail.pos hj p))) p⟩

def endpoints : LocalSquareSubstitution.Enclosed (atom 1) (atom 2) :=
  ⟨refl _,(by change (1:Int)<2; decide),refl _⟩

theorem square_names (x : RepresentedSquarePoint.InUnit X) :
    CutHost.Same (forward (square endpoints) X x) (RepresentedSquarePoint.point X x) :=
  let r := RepresentedSquarePoint.ready x
  FixedSorted.both r.1 r.1 ⟨r.2,r.2⟩

theorem cube_names (x : RepresentedCubePoint.InUnit X) :
    CutHost.Same (forward (cubic endpoints) X x) (RepresentedCubePoint.point X x) :=
  let r := RepresentedCubePoint.ready x
  FixedSorted.both r.1 r.1 ⟨r.2,r.2⟩

theorem sqrt_names (x : RepresentedSquareRoot.InRange X) :
    CutHost.Same (inverse (square endpoints) X x) (RepresentedSquareRoot.point X x) :=
  let r := RepresentedSquareRoot.ready x
  FixedSorted.both r.1 r.1 ⟨r.2,r.2⟩

theorem cube_root_names (x : RepresentedCubeRoot.InRange X) :
    CutHost.Same (inverse (cubic endpoints) X x) (RepresentedCubeRoot.point X x) :=
  let r := RepresentedCubeRoot.ready x
  FixedSorted.both r.1 r.1 ⟨r.2,r.2⟩

theorem follows (c : Chart f a b) (x : Inside a b X) :
    NamedMonotoneTransport.FollowsOn a b f X (forward c X x) := by
  intro n
  obtain ⟨m,e⟩ := RepresentedAffinePullCut.eventually_guess (ExpandingChart.image_ready c x).1
    (ExpandingChart.forward_guess c x) n
  exact ⟨m,fun u h l r=>e _ (ExpandingChart.image_late.mpr ⟨u,NamedWindowTransfer.from_late h ⟨l,r⟩,rfl⟩)⟩

#print axioms square
#print axioms cubic
#print axioms square_names
#print axioms cube_names
#print axioms sqrt_names
#print axioms cube_root_names
#print axioms follows
end ExpandingChartInstances
