import PolynomialPointSubstitution
set_option autoImplicit false
namespace IntrinsicPolynomialSubstitution
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open SignedOrderCore PairArithmetic
open NamedGraph (Agree)
open NamedWindowTransfer (restrict)
open RelationalTail (Family Late Supply)
open CalibrationCharacterization (Ready)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open PolynomialPrimitiveBuilder (graph)
open PolynomialAffineDiagonal (integrand)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (point)
open DirectedWindowCalculus (Orientation directed)
open MovingWindow (atom)
variable {a b r s : Value} {X Y : Point}

theorem inside_supply (ab : le a b) (w : Inside a b X) : Supply (restrict a b X) := by
  intro n
  obtain ⟨v,l,u,p,q,fine,vl,vu⟩ := ClosureTag.exists_estimate X (positive n)
  have lb : le l b := order (fun h=>X.core.apart l p (w.2 l h))
  have au : le a u := order (fun h=>X.core.apart u (w.1 u h) q)
  by_cases t : l.v*a.d<a.v*l.d
  · exact ⟨a,n,Nat.le_refl _,⟨l,u,p,q,fine,weak t,au⟩,refl _,ab⟩
  · exact ⟨l,n,Nat.le_refl _,⟨l,u,p,q,fine,refl _,Spike.Stack.transV vl vu⟩,order t,lb⟩

private theorem inside_pos (ab : le a b) (h : 0<s.v) (w : Inside a b X) :
    Inside (affine r s a) (affine r s b) (point r s X) :=
  RepresentedAffinePoint.inside_image (inside_supply ab w) (fun _=>RepresentedAffinePoint.bounds_pos h)

private theorem inside_neg (ab : le a b) (h : s.v<0) (w : Inside a b X) :
    Inside (affine r s b) (affine r s a) (point r s X) :=
  RepresentedAffinePoint.inside_image (inside_supply ab w) (fun _=>RepresentedAffinePoint.bounds_neg h)

private theorem ready (C : Value) (cs : List Value) (ab : lt a b) (x : Inside a b X) (y : Inside a b Y) :
    Ready (intrinsic (graph cs) x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a) (OneSidedTagObstruction.flat_integrates (anchor_left a) _)
    (PolynomialPrimitiveBuilder.integrable C cs ab) x y

private theorem mirror {F H : Family} (r : Agree F H) :
    Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩


private theorem double_rev {F : Family} (f : Ready F) :
    Agree (OrientedCut.reverse (OrientedCut.reverse F)) F := by
  have s := OrientedCut.supply (OrientedCut.supply f.1)
  have c := OrientedCut.cauchy (OrientedCut.cauchy f.2)
  apply (RelationalTail.same_iff s f.1 c f.2).mpr
  apply JoinAudit.exact_enough s f.1 c f.2
  intro n
  obtain ⟨x,p⟩ := f.1 n
  exact ⟨OrientedCut.neg (OrientedCut.neg x),x,OrientedCut.late.mpr ⟨_,OrientedCut.late.mpr ⟨x,p,rfl⟩,rfl⟩,p,
    by rw [OrientedCut.involution]⟩

def orient_pos (cs : List Value) (h : 0<s.v) (e : Orientation a b X Y) :
    Orientation (affine r s a) (affine r s b) (point r s X) (point r s Y) :=
  match e with
  | .forward q => .forward (RepresentedAffinePoint.span_pos (PolynomialPrimitiveBuilder.dense cs) q h)
  | .backward q => .backward (RepresentedAffinePoint.span_pos (PolynomialPrimitiveBuilder.dense cs) q h)
  | .equal q => .equal (RepresentedAffinePoint.respects r s q)

def orient_neg (cs : List Value) (h : s.v<0) (e : Orientation a b X Y) :
    Orientation (affine r s b) (affine r s a) (point r s X) (point r s Y) :=
  match e with
  | .forward q => .backward (RepresentedAffinePoint.span_neg (PolynomialPrimitiveBuilder.dense cs) q h)
  | .backward q => .forward (RepresentedAffinePoint.span_neg (PolynomialPrimitiveBuilder.dense cs) q h)
  | .equal q => .equal (RepresentedAffinePoint.respects r s q)

theorem oriented_pos (C : Value) (cs : List Value) (ab : lt a b) (h : 0<s.v) (e : Orientation a b X Y) :
    Agree (directed (graph (integrand r s cs)) e) (directed (graph cs) (orient_pos (r:=r) cs h e)) := by
  cases e with
  | forward q => exact PolynomialPointSubstitution.positive r s C cs ab h q
  | backward q => exact mirror (PolynomialPointSubstitution.positive r s C cs ab h q)
  | equal q =>
    have d := (DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable C cs ab)
      (Orientation.equal q)).2
    exact ⟨d,d⟩

theorem oriented_neg (C : Value) (cs : List Value) (ab : lt a b) (h : s.v<0) (e : Orientation a b X Y) :
    Agree (directed (graph (integrand r s cs)) e) (directed (graph cs) (orient_neg (r:=r) cs h e)) := by
  cases e with
  | forward q => exact PolynomialPointSubstitution.negative r s C cs ab h q
  | backward q =>
    have f := PolynomialPointSubstitution.negative r s C cs ab h q
    have w := RepresentedAffinePoint.span_neg (r:=r) (PolynomialPrimitiveBuilder.dense cs) q h
    have g := PolynomialPrimitiveBuilder.integrable C cs (PolynomialPointSubstitution.rational_neg (r:=r) ab h)
    have p := WindowRate.restriction g.1 g.2 w
    exact NamedGraph.trans (OrientedCut.supply (OrientedCut.supply p.1)) (mirror f) (double_rev p)
  | equal q =>
    have d := (DirectedWindowCalculus.directed_ready (PolynomialPrimitiveBuilder.integrable C cs ab)
      (Orientation.equal q)).2
    exact ⟨d,d⟩

theorem positive (C : Value) (cs : List Value) (ab : lt a b) (h : 0<s.v)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (integrand r s cs)) x y)
      (intrinsic (graph cs) (inside_pos (r:=r) (weak ab) h x) (inside_pos (r:=r) (weak ab) h y)) := by
  have wb := PolynomialPointSubstitution.rational_pos (r:=r) ab h
  have xx := inside_pos (r:=r) (weak ab) h x
  have yy := inside_pos (r:=r) (weak ab) h y
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready C _ ab x y) (ready C cs wb xx yy) x y
  intro e
  let e' := orient_pos (r:=r) cs h e
  have f := PolynomialPrimitiveBuilder.integrable C (integrand r s cs) ab
  have g := PolynomialPrimitiveBuilder.integrable C cs wb
  have p := PaddedAnchorChart.directed_read (anchor_left a) f x y e
  have q := PaddedAnchorChart.directed_read (anchor_left (affine r s a)) g xx yy e'
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g e').1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready f e).1 p (oriented_pos (r:=r) C cs ab h e)) ⟨q.2,q.1⟩

theorem negative (C : Value) (cs : List Value) (ab : lt a b) (h : s.v<0)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (integrand r s cs)) x y)
      (intrinsic (graph cs) (inside_neg (r:=r) (weak ab) h x) (inside_neg (r:=r) (weak ab) h y)) := by
  have wb := PolynomialPointSubstitution.rational_neg (r:=r) ab h
  have xx := inside_neg (r:=r) (weak ab) h x
  have yy := inside_neg (r:=r) (weak ab) h y
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready C _ ab x y) (ready C cs wb xx yy) x y
  intro e
  let e' := orient_neg (r:=r) cs h e
  have f := PolynomialPrimitiveBuilder.integrable C (integrand r s cs) ab
  have g := PolynomialPrimitiveBuilder.integrable C cs wb
  have p := PaddedAnchorChart.directed_read (anchor_left a) f x y e
  have q := PaddedAnchorChart.directed_read (anchor_left (affine r s b)) g xx yy e'
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g e').1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready f e).1 p (oriented_neg (r:=r) C cs ab h e)) ⟨q.2,q.1⟩

#print axioms inside_supply
#print axioms oriented_pos
#print axioms oriented_neg
#print axioms positive
#print axioms negative
end IntrinsicPolynomialSubstitution
