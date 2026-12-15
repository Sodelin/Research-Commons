import RepresentedSquareSubstitution1615
import RepresentedSquareRootOrder
set_option autoImplicit false

namespace IntrinsicEndpointAliases
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point rat)
open OrdinaryFreeSeam (Integrates)
open RealWindow (Span)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic anchor anchor_left)
variable {a b : Value} {G : Graph} {X Y U V : Point}

private theorem prefix_span (x : Inside a b X) : Span (anchor a) b (rat (anchor a)) X :=
  ⟨fun _ p=>p,CutHost.left.mpr (x.1 _ (anchor_left a)),x.2⟩

/-- Two endpoint aliases preserve the intrinsic directed integral without
    comparing endpoints or replacing either point object by equality. -/
theorem exact (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) (u : Inside a b U) (v : Inside a b V)
    (xu : CutHost.Same X U) (yv : CutHost.Same Y V) :
    Agree (intrinsic G x y) (intrinsic G u v) := by
  have h := PaddedAnchorChart.extends_integral (anchor_left a) g
  have id : CutHost.Same (rat (anchor a)) (rat (anchor a)) := fun _=>⟨Iff.rfl,Iff.rfl⟩
  exact PrimitiveIncrement.congr
    (PrefixDeterminesIntegral.aliases h (prefix_span y) id yv)
    (PrefixDeterminesIntegral.aliases h (prefix_span x) id xu)
#print axioms exact
end IntrinsicEndpointAliases

namespace RootedSquareSubstitution
open CutHost (Point)
open RationalDensity (Graph)
open OrdinaryFreeSeam (Integrates)
open RationalSquareObstruction (squarePulled)
open SquarePreimageAdmission (PreimageDense)
open MovingWindow (atom)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open RepresentedSquareRoot (InRange point inside onto)
open RealWindow (Span readings)
variable {G : Graph} {U V : Point}

theorem order_free (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (u : InRange U) (v : InRange V) :
    Agree (intrinsic (squarePulled G) (inside u) (inside v)) (intrinsic G u v) := by
  let x := RepresentedSquarePoint.inside (inside u)
  let y := RepresentedSquarePoint.inside (inside v)
  have first := RepresentedSquareSubstitution.order_free g d (inside u) (inside v)
  have second := IntrinsicEndpointAliases.exact g x y u v (onto u) (onto v)
  have s := IntrinsicDirectedAnchor.ready (anchor_left (atom 1))
    (OneSidedTagObstruction.flat_integrates (anchor_left (atom 1)) (atom 0)) g x y
  exact NamedGraph.trans s.1 first second

theorem source_span (u : InRange U) (v : InRange V) (h : CutHost.less U V) :
    Span (atom 1) (atom 2) (point U u) (point V v) :=
  ⟨(inside u).1,(RepresentedSquareRootOrder.strict u v).mpr h,(inside v).2⟩

theorem strict (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (u : InRange U) (v : InRange V)
    (h : CutHost.less U V) :
    Agree (readings (squarePulled G) (atom 1) (atom 2) (point U u) (point V v))
      (readings G (atom 1) (atom 4) U V) := by
  have s := source_span u v h
  have p := RepresentedSquareEdges.span (inside u) (inside v) s.2.1
  have e := RepresentedSquareSubstitution.strict g d (inside u) (inside v) s
  exact NamedGraph.trans (WindowRate.restriction g.1 g.2 p).1 e
    (PrefixDeterminesIntegral.aliases g p (onto u) (onto v))

#print axioms order_free
#print axioms source_span
#print axioms strict
end RootedSquareSubstitution
