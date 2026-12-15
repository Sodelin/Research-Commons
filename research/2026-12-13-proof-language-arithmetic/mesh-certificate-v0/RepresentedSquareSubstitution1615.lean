import NamedMonotoneTransport1615
import SquareSubintervalReadout1615
import RepresentedSquareEdges
set_option autoImplicit false
namespace RepresentedSquareSubstitution
open ModulusZone (Value)
open CutHost (Point)
open RationalDensity (Graph)
open OrdinaryFreeSeam (Integrates)
open SquareTaggedTransport (sq square_le)
open RationalSquareObstruction (squarePulled)
open SquarePreimageAdmission (PreimageDense)
open RepresentedSquarePoint (InUnit point)
open MovingWindow (atom)
open RealWindow (Span readings)
open NamedGraph (Agree)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
variable {G : Graph} {X Y : Point}

private theorem follows (p : InUnit X) :
    NamedMonotoneTransport.FollowsOn (atom 1) (atom 2) sq X (point X p) := by
  intro n
  obtain ⟨m,e⟩ := RepresentedSquareEdges.eventually p n
  exact ⟨m,fun x h l u=>e x h ⟨l,u⟩⟩

theorem strict (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (hx : InUnit X) (hy : InUnit Y)
    (s : Span (atom 1) (atom 2) X Y) :
    Agree (readings (squarePulled G) (atom 1) (atom 2) X Y)
      (readings G (atom 1) (atom 4) (point X hx) (point Y hy)) := by
  have h := ((SquareSubstitutionIff.exact g).mp d).1
  have p : Span (atom 1) (atom 4) (point X hx) (point Y hy) :=
    ⟨(RepresentedSquarePoint.inside hx).1,RepresentedSquarePoint.preserves hx hy s.2.1,
      (RepresentedSquarePoint.inside hy).2⟩
  apply NamedMonotoneTransport.exact sq h g s p (follows hx) (follows hy)
  · intro x y ax xy yb
    have v : 0<x.v := by
      change (1:Int)*x.d≤x.v*1 at ax
      rw [Int.one_mul,timesComm x.v 1,Int.one_mul] at ax
      exact tri x.pos ax
    exact ⟨square_le (refl _) ax,StrictSquareWindow.strictly_increasing v xy,
      square_le (Spike.Stack.transV ax (weak xy)) yb⟩
  · exact fun _ _ ax xy yb=>SquareSubintervalReadout.exact_ordinary g ax xy yb

theorem from_span (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (s : Span (atom 1) (atom 2) X Y) :
    Agree (readings (squarePulled G) (atom 1) (atom 2) X Y)
      (readings G (atom 1) (atom 4)
        (point X (RepresentedSquareEdges.membership s).1)
        (point Y (RepresentedSquareEdges.membership s).2)) :=
  strict g d (RepresentedSquareEdges.membership s).1 (RepresentedSquareEdges.membership s).2 s

#print axioms from_span
open DirectedWindowCalculus (Orientation directed)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ClosureTag (Inside)
open CalibrationCharacterization (Ready)

def orient (hx : InUnit X) (hy : InUnit Y) (o : Orientation (atom 1) (atom 2) X Y) :
    Orientation (atom 1) (atom 4) (point X hx) (point Y hy) :=
  match o with
  | .forward e => .forward ⟨(RepresentedSquarePoint.inside hx).1,
      RepresentedSquarePoint.preserves hx hy e.2.1,(RepresentedSquarePoint.inside hy).2⟩
  | .backward e => .backward ⟨(RepresentedSquarePoint.inside hy).1,
      RepresentedSquarePoint.preserves hy hx e.2.1,(RepresentedSquarePoint.inside hx).2⟩
  | .equal e => .equal (RepresentedSquarePoint.respects hx hy e)

private theorem mirror {F H : RelationalTail.Family} (r : Agree F H) :
    Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : RelationalTail.Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

theorem oriented (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (hx : InUnit X) (hy : InUnit Y)
    (o : Orientation (atom 1) (atom 2) X Y) :
    Agree (directed (squarePulled G) o) (directed G (orient hx hy o)) := by
  cases o with
  | forward e => exact strict g d hx hy e
  | backward e => exact mirror (strict g d hy hx e)
  | equal e =>
    have f := ((SquareSubstitutionIff.exact g).mp d).1
    have c := (DirectedWindowCalculus.directed_ready f (Orientation.equal e)).2
    exact ⟨c,c⟩

private theorem ready {H : Graph} {a b : Value} {U V : Point}
    (g : Integrates H a b) (x : Inside a b U) (y : Inside a b V) :
    Ready (intrinsic H x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a) (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

theorem order_free (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (x : InUnit X) (y : InUnit Y) :
    Agree (intrinsic (squarePulled G) x y)
      (intrinsic G (RepresentedSquarePoint.inside x) (RepresentedSquarePoint.inside y)) := by
  let u := RepresentedSquarePoint.inside x
  let v := RepresentedSquarePoint.inside y
  have f := ((SquareSubstitutionIff.exact g).mp d).1
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready f x y) (ready g u v) x y
  intro o
  let q := orient x y o
  have A := PaddedAnchorChart.directed_read (anchor_left (atom 1)) f x y o
  have B := PaddedAnchorChart.directed_read (anchor_left (atom 1)) g u v q
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g q).1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready f o).1 A (oriented g d x y o))
    ⟨B.2,B.1⟩

#print axioms oriented
#print axioms order_free
#print axioms strict
end RepresentedSquareSubstitution
