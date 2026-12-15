import RootedSquareSubstitution
set_option autoImplicit false

namespace LocalSquareSubstitution
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point less)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open RationalSquareObstruction (squarePulled)
open SquarePreimageAdmission (PreimageDense)
open MovingWindow (atom)
open NamedGraph (Agree)
open RealWindow (Span readings)
open WindowSlope (le)
open CutAudit (lt)
open SquareTaggedTransport (sq square_le)
open SignedOrderCore PairArithmetic
open RepresentedSquarePoint (InUnit)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open DirectedWindowCalculus (Orientation directed)
open Spike.Stack (transV)
variable {G : Graph} {X Y U V : Point} {a b : Value}

def Enclosed (a b : Value) :=
  le (atom 1) a ∧ lt a b ∧ le b (atom 2)

def unit (p : Enclosed a b) (x : Inside a b X) : InUnit X :=
  IntrinsicWindowTransport.inside_grow p.1 p.2.2 x

theorem integrable (g : Integrates G (atom 1) (atom 4)) (p : Enclosed a b)
    (d : PreimageDense G a b) : Integrates (squarePulled G) a b :=
  ((SquareSubintervalReadout.local_iff g p.1 p.2.1 p.2.2).mp d).1

private theorem follow (p : Enclosed a b) (hx : InUnit X) :
    NamedMonotoneTransport.FollowsOn a b sq X (RepresentedSquarePoint.point X hx) := by
  intro n
  obtain ⟨i,e⟩ := RepresentedSquareEdges.eventually hx n
  exact ⟨i,fun x h ax xb=>e x h ⟨transV p.1 ax,transV xb p.2.2⟩⟩

private theorem local_bounds {x y : Value} (p : Enclosed a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    le (atom 1) (sq x) ∧ lt (sq x) (sq y) ∧ le (sq y) (atom 4) := by
  have l := transV p.1 ax
  have w : 0<x.v := by
    change 1*x.d≤x.v*1 at l
    rw [Int.one_mul,timesComm x.v 1,Int.one_mul] at l
    exact tri x.pos l
  exact ⟨square_le (refl _) l,StrictSquareWindow.strictly_increasing w xy,
    square_le (transV l (weak xy)) (transV yb p.2.2)⟩

theorem strict (g : Integrates G (atom 1) (atom 4))
    (p : Enclosed a b) (d : PreimageDense G a b) (x : InUnit X) (y : InUnit Y)
    (s : Span a b X Y) :
    Agree (readings (squarePulled G) a b X Y)
      (readings G (atom 1) (atom 4)
        (RepresentedSquarePoint.point X x) (RepresentedSquarePoint.point Y y)) := by
  have l := integrable g p d
  have t := RepresentedSquareEdges.span x y s.2.1
  exact NamedMonotoneTransport.exact sq l g s t (follow p x) (follow p y)
    (fun x y ax xy yb=>local_bounds p ax xy yb)
    (fun _ _ ax xy yb=>SquareSubintervalReadout.exact_ordinary g
      (transV p.1 ax) xy (transV yb p.2.2))

theorem rooted_strict (g : Integrates G (atom 1) (atom 4))
    (p : Enclosed a b) (d : PreimageDense G a b)
    (u : RepresentedSquareRoot.InRange U) (v : RepresentedSquareRoot.InRange V)
    (l : Inside a b (RepresentedSquareRoot.point U u))
    (r : Inside a b (RepresentedSquareRoot.point V v))
    (s : less U V) :
    Agree (readings (squarePulled G) a b (RepresentedSquareRoot.point U u) (RepresentedSquareRoot.point V v))
      (readings G (atom 1) (atom 4) U V) := by
  have q := (RepresentedSquareRootOrder.strict u v).mpr s
  have src : Span a b (RepresentedSquareRoot.point U u) (RepresentedSquareRoot.point V v) :=
    ⟨l.1,q,r.2⟩
  have t := RepresentedSquareEdges.span (RepresentedSquareRoot.inside u) (RepresentedSquareRoot.inside v) q
  have h := strict g p d (RepresentedSquareRoot.inside u) (RepresentedSquareRoot.inside v) src
  exact NamedGraph.trans (WindowRate.restriction g.1 g.2 t).1 h
    (PrefixDeterminesIntegral.aliases g t (RepresentedSquareRoot.onto u) (RepresentedSquareRoot.onto v))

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

private theorem ready {H : Graph} {a b : Value} {X Y : Point} (g : Integrates H a b)
    (x : Inside a b X) (y : Inside a b Y) : CalibrationCharacterization.Ready (intrinsic H x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

def root_orient (u : RepresentedSquareRoot.InRange U) (v : RepresentedSquareRoot.InRange V)
    (e : Orientation a b (RepresentedSquareRoot.point U u) (RepresentedSquareRoot.point V v)) :
    Orientation (atom 1) (atom 4) U V :=
  match e with
  | .forward s => .forward ⟨u.1,(RepresentedSquareRootOrder.strict u v).mp s.2.1,v.2⟩
  | .backward s => .backward ⟨v.1,(RepresentedSquareRootOrder.strict v u).mp s.2.1,u.2⟩
  | .equal s => .equal ((RepresentedSquareRootOrder.semantic u v).mp s)

theorem rooted_oriented (g : Integrates G (atom 1) (atom 4))
    (p : Enclosed a b) (d : PreimageDense G a b)
    (u : RepresentedSquareRoot.InRange U) (v : RepresentedSquareRoot.InRange V)
    (l : Inside a b (RepresentedSquareRoot.point U u))
    (r : Inside a b (RepresentedSquareRoot.point V v))
    (e : Orientation a b (RepresentedSquareRoot.point U u) (RepresentedSquareRoot.point V v)) :
    Agree (directed (squarePulled G) e) (directed G (root_orient u v e)) := by
  cases e with
  | forward s => exact rooted_strict g p d u v l r ((RepresentedSquareRootOrder.strict u v).mp s.2.1)
  | backward s => exact mirror (rooted_strict g p d v u r l ((RepresentedSquareRootOrder.strict v u).mp s.2.1))
  | equal s =>
    have c := (DirectedWindowCalculus.directed_ready (integrable g p d) (Orientation.equal s)).2
    exact ⟨c,c⟩

theorem rooted_order_free (g : Integrates G (atom 1) (atom 4))
    (p : Enclosed a b) (d : PreimageDense G a b)
    (u : RepresentedSquareRoot.InRange U) (v : RepresentedSquareRoot.InRange V)
    (l : Inside a b (RepresentedSquareRoot.point U u))
    (r : Inside a b (RepresentedSquareRoot.point V v)) :
    Agree (intrinsic (squarePulled G) l r) (intrinsic G u v) := by
  have f := integrable g p d
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready f l r) (ready g u v) l r
  intro o
  let q := root_orient u v o
  have A := PaddedAnchorChart.directed_read (anchor_left a) f l r o
  have B := PaddedAnchorChart.directed_read (anchor_left (atom 1)) g u v q
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g q).1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready f o).1 A (rooted_oriented g p d u v l r o))
    ⟨B.2,B.1⟩

#print axioms integrable
#print axioms strict
#print axioms rooted_strict
#print axioms rooted_oriented
#print axioms rooted_order_free
end LocalSquareSubstitution
