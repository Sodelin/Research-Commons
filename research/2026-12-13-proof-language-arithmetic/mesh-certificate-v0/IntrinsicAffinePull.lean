import RepresentedAffinePullCut
set_option autoImplicit false
namespace IntrinsicAffinePull
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open SignedOrderCore PairArithmetic
open NamedGraph (Agree)
open RelationalTail (Family Late Supply)
open CalibrationCharacterization (Ready)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open DirectedWindowCalculus (Orientation directed)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (point)
open CanonicalAffinePull (pull)
open MovingWindow (atom)
variable {a b r s : Value} {G H : Graph} {X Y : Point}

private theorem ready (h : Integrates G a b) (x : Inside a b X) (y : Inside a b Y) :
    Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a) (OneSidedTagObstruction.flat_integrates (anchor_left a) _) h x y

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


def orient_pos (d : Dense H a b) (h : 0<s.v) (e : Orientation a b X Y) :
    Orientation (affine r s a) (affine r s b) (point r s X) (point r s Y) :=
  match e with
  | .forward q => .forward (RepresentedAffinePoint.span_pos d q h)
  | .backward q => .backward (RepresentedAffinePoint.span_pos d q h)
  | .equal q => .equal (RepresentedAffinePoint.respects r s q)

def orient_neg (d : Dense H a b) (h : s.v<0) (e : Orientation a b X Y) :
    Orientation (affine r s b) (affine r s a) (point r s X) (point r s Y) :=
  match e with
  | .forward q => .backward (RepresentedAffinePoint.span_neg d q h)
  | .backward q => .forward (RepresentedAffinePoint.span_neg d q h)
  | .equal q => .equal (RepresentedAffinePoint.respects r s q)

theorem oriented_pos (hs : 0<s.v) (g : Integrates G (affine r s a) (affine r s b))
    (e : Orientation a b X Y) :
    Agree (directed (pull r s G) e) (directed G (orient_pos (r:=r)
      (OrdinaryTag.supply.mp (CanonicalAffinePull.integral_pos hs g).1.1).2 hs e)) := by
  cases e with
  | forward q => exact RepresentedAffinePullCut.positive hs g q
  | backward q => exact mirror (RepresentedAffinePullCut.positive hs g q)
  | equal q =>
    have f := (CanonicalAffinePull.integral_pos hs g).1
    have d := (DirectedWindowCalculus.directed_ready f (Orientation.equal q)).2
    exact ⟨d,d⟩

theorem oriented_neg (hs : s.v<0) (g : Integrates G (affine r s b) (affine r s a))
    (e : Orientation a b X Y) :
    Agree (directed (pull r s G) e) (directed G (orient_neg (r:=r)
      (OrdinaryTag.supply.mp (CanonicalAffinePull.integral_neg hs g).1.1).2 hs e)) := by
  cases e with
  | forward q => exact RepresentedAffinePullCut.negative hs g q
  | backward q =>
    have f := RepresentedAffinePullCut.negative hs g q
    have d := (OrdinaryTag.supply.mp (CanonicalAffinePull.integral_neg hs g).1.1).2
    have w := RepresentedAffinePoint.span_neg (r:=r) d q hs
    have p := WindowRate.restriction g.1 g.2 w
    exact NamedGraph.trans (OrientedCut.supply (OrientedCut.supply p.1)) (mirror f) (double_rev p)
  | equal q =>
    have f := (CanonicalAffinePull.integral_neg hs g).1
    have d := (DirectedWindowCalculus.directed_ready f (Orientation.equal q)).2
    exact ⟨d,d⟩

theorem positive (hs : 0<s.v) (g : Integrates G (affine r s a) (affine r s b))
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (pull r s G) x y)
      (intrinsic G ((AffineOrderIsomorphism.inside_pos (r:=r) a b X hs).mpr x)
        ((AffineOrderIsomorphism.inside_pos (r:=r) a b Y hs).mpr y)) := by
  have xx := (AffineOrderIsomorphism.inside_pos (r:=r) a b X hs).mpr x
  have yy := (AffineOrderIsomorphism.inside_pos (r:=r) a b Y hs).mpr y
  have f := (CanonicalAffinePull.integral_pos hs g).1
  have d := (OrdinaryTag.supply.mp f.1).2
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready f x y) (ready g xx yy) x y
  intro e
  let e' := orient_pos (r:=r) d hs e
  have p := PaddedAnchorChart.directed_read (anchor_left a) f x y e
  have q := PaddedAnchorChart.directed_read (anchor_left (affine r s a)) g xx yy e'
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g e').1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready f e).1 p (oriented_pos hs g e)) ⟨q.2,q.1⟩

theorem negative (hs : s.v<0) (g : Integrates G (affine r s b) (affine r s a))
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (pull r s G) x y)
      (intrinsic G ((AffineOrderIsomorphism.inside_neg (r:=r) a b X hs).mpr x)
        ((AffineOrderIsomorphism.inside_neg (r:=r) a b Y hs).mpr y)) := by
  have xx := (AffineOrderIsomorphism.inside_neg (r:=r) a b X hs).mpr x
  have yy := (AffineOrderIsomorphism.inside_neg (r:=r) a b Y hs).mpr y
  have f := (CanonicalAffinePull.integral_neg hs g).1
  have d := (OrdinaryTag.supply.mp f.1).2
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready f x y) (ready g xx yy) x y
  intro e
  let e' := orient_neg (r:=r) d hs e
  have p := PaddedAnchorChart.directed_read (anchor_left a) f x y e
  have q := PaddedAnchorChart.directed_read (anchor_left (affine r s b)) g xx yy e'
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g e').1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready f e).1 p (oriented_neg hs g e)) ⟨q.2,q.1⟩


/-- A supplied source graph can be strictly smaller than the canonical pull.
    Every admitted tag still has the correct affine target witness. -/
theorem matched_pos (p : AffineSaturatedTransport.AliasMatches r s H G) (hs : 0<s.v)
    (h : Supply (OrdinaryTag.ordinary H a b)) (g : Integrates G (affine r s a) (affine r s b))
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates H a b ∧ Agree (intrinsic H x y)
      (intrinsic G ((AffineOrderIsomorphism.inside_pos (r:=r) a b X hs).mpr x)
        ((AffineOrderIsomorphism.inside_pos (r:=r) a b Y hs).mpr y)) := by
  have f := (AffineSaturatedTransport.recover_pos p hs h g).1
  have c := (CanonicalAffinePull.integral_pos hs g).1
  have e : IntrinsicWindowTransport.Inclusion H (pull r s G) a b :=
    fun t w _ _ h=>p t w h
  exact ⟨f,NamedGraph.trans (ready c x y).1 (IntrinsicWindowTransport.grow (refl _) (refl _) e f c x y)
    (positive hs g x y)⟩

theorem matched_neg (p : AffineSaturatedTransport.AliasMatches r s H G) (hs : s.v<0)
    (h : Supply (OrdinaryTag.ordinary H a b)) (g : Integrates G (affine r s b) (affine r s a))
    (x : Inside a b X) (y : Inside a b Y) :
    Integrates H a b ∧ Agree (intrinsic H x y)
      (intrinsic G ((AffineOrderIsomorphism.inside_neg (r:=r) a b X hs).mpr x)
        ((AffineOrderIsomorphism.inside_neg (r:=r) a b Y hs).mpr y)) := by
  have f := (AffineSaturatedTransport.recover_neg p hs h g).1
  have c := (CanonicalAffinePull.integral_neg hs g).1
  have e : IntrinsicWindowTransport.Inclusion H (pull r s G) a b :=
    fun t w _ _ h=>p t w h
  exact ⟨f,NamedGraph.trans (ready c x y).1 (IntrinsicWindowTransport.grow (refl _) (refl _) e f c x y)
    (negative hs g x y)⟩

#print axioms matched_pos
#print axioms matched_neg
#print axioms orient_pos
#print axioms orient_neg
#print axioms oriented_pos
#print axioms oriented_neg
#print axioms positive
#print axioms negative
end IntrinsicAffinePull
