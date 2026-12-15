import RepresentedCubeRoot
import CubeTagIntegration
import NamedMonotoneTransport1615
import RootedSquareSubstitution
set_option autoImplicit false

namespace LocalCubeSubstitution
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point less)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open CubeTagIntegration (pull PreimageDense)
open MovingWindow (atom)
open NamedGraph (Agree)
open RealWindow (Span readings)
open WindowSlope (le)
open CutAudit (lt)
open CubicTiltFTC (cube)
open SignedOrderCore PairArithmetic
open RepresentedCubePoint (InUnit)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open DirectedWindowCalculus (Orientation directed)
open Spike.Stack (transV)
variable {G : Graph} {X Y U V : Point} {a b : Value}

open LocalSquareSubstitution (Enclosed)

def unit (p : Enclosed a b) (x : Inside a b X) : InUnit X :=
  IntrinsicWindowTransport.inside_grow p.1 p.2.2 x

theorem integrable (g : Integrates G (atom 1) (atom 8)) (p : Enclosed a b)
    (d : PreimageDense G a b) : Integrates (pull G) a b :=
  (CubeTagIntegration.recover p g d).1

private theorem follow (p : Enclosed a b) (hx : InUnit X) :
    NamedMonotoneTransport.FollowsOn a b cube X (RepresentedCubePoint.point X hx) := by
  intro n
  obtain ⟨i,e⟩ := RepresentedCubeEdges.eventually hx n
  exact ⟨i,fun x h ax xb=>e x h ⟨transV p.1 ax,transV xb p.2.2⟩⟩

private theorem local_bounds {x y : Value} (p : Enclosed a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) :
    le (atom 1) (cube x) ∧ lt (cube x) (cube y) ∧ le (cube y) (atom 8) := by
  have l := transV p.1 ax
  exact ⟨CubeWindowGeometry.positive_weak (refl _) l,
    CubeWindowGeometry.positive_order l xy,
    CubeWindowGeometry.positive_weak (transV l (weak xy)) (transV yb p.2.2)⟩

theorem strict (g : Integrates G (atom 1) (atom 8))
    (p : Enclosed a b) (d : PreimageDense G a b) (x : InUnit X) (y : InUnit Y)
    (s : Span a b X Y) :
    Agree (readings (pull G) a b X Y)
      (readings G (atom 1) (atom 8)
        (RepresentedCubePoint.point X x) (RepresentedCubePoint.point Y y)) := by
  have l := integrable g p d
  have t := RepresentedCubeEdges.span x y s.2.1
  exact NamedMonotoneTransport.exact cube l g s t (follow p x) (follow p y)
    (fun x y ax xy yb=>local_bounds p ax xy yb)
    (fun _ _ ax xy yb=>by
      have h := (IntrinsicNamedAddition.restrict l ax xy yb).1
      exact (CubeTagIntegration.recover ⟨transV p.1 ax,xy,transV yb p.2.2⟩ g
        (CubeTagIntegration.density.mp (OrdinaryTag.supply.mp h.1).2)).2)

theorem rooted_strict (g : Integrates G (atom 1) (atom 8))
    (p : Enclosed a b) (d : PreimageDense G a b)
    (u : RepresentedCubeRoot.InRange U) (v : RepresentedCubeRoot.InRange V)
    (l : Inside a b (RepresentedCubeRoot.point U u))
    (r : Inside a b (RepresentedCubeRoot.point V v))
    (s : less U V) :
    Agree (readings (pull G) a b (RepresentedCubeRoot.point U u) (RepresentedCubeRoot.point V v))
      (readings G (atom 1) (atom 8) U V) := by
  have q := (RepresentedCubeRootOrder.strict u v).mpr s
  have src : Span a b (RepresentedCubeRoot.point U u) (RepresentedCubeRoot.point V v) :=
    ⟨l.1,q,r.2⟩
  have t := RepresentedCubeEdges.span (RepresentedCubeRoot.inside u) (RepresentedCubeRoot.inside v) q
  have h := strict g p d (RepresentedCubeRoot.inside u) (RepresentedCubeRoot.inside v) src
  exact NamedGraph.trans (WindowRate.restriction g.1 g.2 t).1 h
    (PrefixDeterminesIntegral.aliases g t (RepresentedCubeRoot.onto u) (RepresentedCubeRoot.onto v))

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

def root_orient (u : RepresentedCubeRoot.InRange U) (v : RepresentedCubeRoot.InRange V)
    (e : Orientation a b (RepresentedCubeRoot.point U u) (RepresentedCubeRoot.point V v)) :
    Orientation (atom 1) (atom 8) U V :=
  match e with
  | .forward s => .forward ⟨u.1,(RepresentedCubeRootOrder.strict u v).mp s.2.1,v.2⟩
  | .backward s => .backward ⟨v.1,(RepresentedCubeRootOrder.strict v u).mp s.2.1,u.2⟩
  | .equal s => .equal ((RepresentedCubeRootOrder.semantic u v).mp s)

theorem rooted_oriented (g : Integrates G (atom 1) (atom 8))
    (p : Enclosed a b) (d : PreimageDense G a b)
    (u : RepresentedCubeRoot.InRange U) (v : RepresentedCubeRoot.InRange V)
    (l : Inside a b (RepresentedCubeRoot.point U u))
    (r : Inside a b (RepresentedCubeRoot.point V v))
    (e : Orientation a b (RepresentedCubeRoot.point U u) (RepresentedCubeRoot.point V v)) :
    Agree (directed (pull G) e) (directed G (root_orient u v e)) := by
  cases e with
  | forward s => exact rooted_strict g p d u v l r ((RepresentedCubeRootOrder.strict u v).mp s.2.1)
  | backward s => exact mirror (rooted_strict g p d v u r l ((RepresentedCubeRootOrder.strict v u).mp s.2.1))
  | equal s =>
    have c := (DirectedWindowCalculus.directed_ready (integrable g p d) (Orientation.equal s)).2
    exact ⟨c,c⟩

theorem rooted_order_free (g : Integrates G (atom 1) (atom 8))
    (p : Enclosed a b) (d : PreimageDense G a b)
    (u : RepresentedCubeRoot.InRange U) (v : RepresentedCubeRoot.InRange V)
    (l : Inside a b (RepresentedCubeRoot.point U u))
    (r : Inside a b (RepresentedCubeRoot.point V v)) :
    Agree (intrinsic (pull G) l r) (intrinsic G u v) := by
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
end LocalCubeSubstitution
