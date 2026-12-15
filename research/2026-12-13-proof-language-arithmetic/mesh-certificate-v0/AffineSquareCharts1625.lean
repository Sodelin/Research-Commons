import SquareSubintervalReadout1615
import ConverseAffineIntegrability
import IntrinsicAffinePull
import RepresentedSquareSubstitution1615
set_option autoImplicit false
namespace AffineSquareCharts
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open MovingWindow (atom)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)
open OrientedCut (reverse)
open PolynomialAffineCompiler (affine)
open CanonicalAffinePull (pull)
open SquareTaggedTransport (sq square_le)
open RationalSquareObstruction (squarePulled)
open SquarePreimageAdmission (PreimageDense)
open SignedOrderCore PairArithmetic
variable {G : Graph} {a b r s : Value}

def chart (r s : Value) (G : Graph) : Graph := pull r s (squarePulled G)

open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open RealLinear (mul)

def direct (r s : Value) (G : Graph) : Graph :=
  fun x w=>let t := affine r s x
    ∃ z v, G z v ∧ Same (sq t) z ∧ Same w (mul (mul v (add t t)) s)

private theorem mul_comm (x y : Value) : mul x y=mul y x := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

private theorem squared_alias {x y : Value} (h : Same x y) : Same (sq x) (sq y) := by
  have p := QuadraticTiltFTC.cm h x
  rw [mul_comm y x] at p
  exact same_trans p (QuadraticTiltFTC.cm h y)

theorem direct_graph (x w : Value) : chart r s G x w ↔ direct r s G x w := by
  constructor
  · rintro ⟨u,t,⟨z,v,h,e,q⟩,p,j⟩
    have k := GaugeReplay.carryAdd p p
    have mk := QuadraticTiltFTC.cm k v
    rw [mul_comm _ v,mul_comm _ v] at mk
    exact ⟨z,v,h,same_trans (squared_alias p).symm e,
      same_trans j (QuadraticTiltFTC.cm (same_trans q mk) s)⟩
  · rintro ⟨z,v,h,e,q⟩
    exact ⟨_,affine r s x,⟨z,v,h,e,rfl⟩,rfl,q⟩

theorem direct_integrable :
    Integrates (chart r s G) a b ↔ Integrates (direct r s G) a b :=
  ⟨fun g=>(CanonicalAffineGraphComposition.window_congr direct_graph g).1,
    fun g=>(CanonicalAffineGraphComposition.window_congr (fun x w=>(direct_graph x w).symm) g).1⟩

theorem direct_readout (g : Integrates (chart r s G) a b) :
    Agree (ordinary (chart r s G) a b) (ordinary (direct r s G) a b) :=
  (CanonicalAffineGraphComposition.window_congr direct_graph g).2

#print axioms direct_integrable
#print axioms direct_readout
#print axioms direct_graph
private theorem mirror {F H : RelationalTail.Family} (e : Agree F H) :
    Agree (reverse F) (reverse H) := by
  have h {U V : RelationalTail.Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (reverse V) (reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h e.2,h e.1⟩

private theorem positive_num (x : Value) (h : le (atom 1) x) : 0<x.v := by
  change (1:Int)*x.d≤x.v*1 at h
  rw [Int.one_mul,timesComm x.v 1,Int.one_mul] at h
  exact tri x.pos h

theorem positive (g : Integrates G (atom 1) (atom 4)) (hs : 0<s.v) (ab : lt a b)
    (l : le (atom 1) (affine r s a)) (u : le (affine r s b) (atom 2)) :
    PreimageDense G (affine r s a) (affine r s b) ↔
      Integrates (chart r s G) a b ∧
      Agree (ordinary (chart r s G) a b) (ordinary G (sq (affine r s a)) (sq (affine r s b))) := by
  have t := (CanonicalAffinePull.lt_pos (r:=r) hs).mpr ab
  have H := SquareSubintervalReadout.local_iff g l t u
  constructor
  · intro d
    obtain ⟨h,e⟩ := H.mp d
    have k := CanonicalAffinePull.integral_pos hs h
    exact ⟨k.1,NamedGraph.trans h.1 k.2 e⟩
  · intro d
    have h := (ConverseAffineIntegrability.positive hs).mp d.1
    exact H.mpr ⟨h,SquareSubintervalReadout.exact_ordinary g l t u⟩

theorem negative (g : Integrates G (atom 1) (atom 4)) (hs : s.v<0) (ab : lt a b)
    (l : le (atom 1) (affine r s b)) (u : le (affine r s a) (atom 2)) :
    PreimageDense G (affine r s b) (affine r s a) ↔
      Integrates (chart r s G) a b ∧
      Agree (ordinary (chart r s G) a b) (reverse (ordinary G (sq (affine r s b)) (sq (affine r s a)))) := by
  have t := (CanonicalAffinePull.lt_neg (r:=r) hs).mpr ab
  have H := SquareSubintervalReadout.local_iff g l t u
  constructor
  · intro d
    obtain ⟨h,e⟩ := H.mp d
    have k := CanonicalAffinePull.integral_neg hs h
    exact ⟨k.1,NamedGraph.trans (OrientedCut.supply h.1) k.2 (mirror e)⟩
  · intro d
    have h := (ConverseAffineIntegrability.negative hs).mp d.1
    exact H.mpr ⟨h,SquareSubintervalReadout.exact_ordinary g l t u⟩

open CutHost (Point)
open ClosureTag (Inside)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open RepresentedAffinePoint (point)
open CalibrationCharacterization (Ready)
variable {X Y : Point}

def inside_pos (hs : 0<s.v) (l : le (atom 1) (affine r s a))
    (u : le (affine r s b) (atom 2)) (x : Inside a b X) :
    RepresentedSquarePoint.InUnit (point r s X) :=
  IntrinsicWindowTransport.inside_grow l u
    ((AffineOrderIsomorphism.inside_pos (r:=r) a b X hs).mpr x)

def inside_neg (hs : s.v<0) (l : le (atom 1) (affine r s b))
    (u : le (affine r s a) (atom 2)) (x : Inside a b X) :
    RepresentedSquarePoint.InUnit (point r s X) :=
  IntrinsicWindowTransport.inside_grow l u
    ((AffineOrderIsomorphism.inside_neg (r:=r) a b X hs).mpr x)

private theorem ready {H : Graph} {a b : Value} {U V : Point}
    (g : Integrates H a b) (x : Inside a b U) (y : Inside a b V) :
    Ready (intrinsic H x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

theorem represented_pos (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (hs : 0<s.v) (ab : lt a b)
    (l : le (atom 1) (affine r s a)) (u : le (affine r s b) (atom 2))
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (chart r s G) x y)
      (intrinsic G (RepresentedSquarePoint.inside (inside_pos hs l u x))
        (RepresentedSquarePoint.inside (inside_pos hs l u y))) := by
  have H := ((SquareSubstitutionIff.exact g).mp d).1
  have h := (IntrinsicNamedAddition.restrict H l ((CanonicalAffinePull.lt_pos (r:=r) hs).mpr ab) u).1
  have x' := (AffineOrderIsomorphism.inside_pos (r:=r) a b X hs).mpr x
  have y' := (AffineOrderIsomorphism.inside_pos (r:=r) a b Y hs).mpr y
  have A := IntrinsicAffinePull.positive hs h x y
  have B := IntrinsicWindowTransport.grow l u (fun _ _ _ _ v=>v) h H x' y'
  exact NamedGraph.trans (ready H (inside_pos hs l u x) (inside_pos hs l u y)).1
    (NamedGraph.trans (ready h x' y').1 A B)
    (RepresentedSquareSubstitution.order_free g d (inside_pos hs l u x) (inside_pos hs l u y))

theorem represented_neg (g : Integrates G (atom 1) (atom 4))
    (d : PreimageDense G (atom 1) (atom 2)) (hs : s.v<0) (ab : lt a b)
    (l : le (atom 1) (affine r s b)) (u : le (affine r s a) (atom 2))
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (chart r s G) x y)
      (intrinsic G (RepresentedSquarePoint.inside (inside_neg hs l u x))
        (RepresentedSquarePoint.inside (inside_neg hs l u y))) := by
  have H := ((SquareSubstitutionIff.exact g).mp d).1
  have h := (IntrinsicNamedAddition.restrict H l ((CanonicalAffinePull.lt_neg (r:=r) hs).mpr ab) u).1
  have x' := (AffineOrderIsomorphism.inside_neg (r:=r) a b X hs).mpr x
  have y' := (AffineOrderIsomorphism.inside_neg (r:=r) a b Y hs).mpr y
  have A := IntrinsicAffinePull.negative hs h x y
  have B := IntrinsicWindowTransport.grow l u (fun _ _ _ _ v=>v) h H x' y'
  exact NamedGraph.trans (ready H (inside_neg hs l u x) (inside_neg hs l u y)).1
    (NamedGraph.trans (ready h x' y').1 A B)
    (RepresentedSquareSubstitution.order_free g d (inside_neg hs l u x) (inside_neg hs l u y))

theorem direct_intrinsic (g : Integrates (chart r s G) a b) (x : Inside a b X)
    (y : Inside a b Y) : Agree (intrinsic (chart r s G) x y) (intrinsic (direct r s G) x y) :=
  IntrinsicWindowTransport.grow (refl _) (refl _)
    (fun z v _ _ h=>(direct_graph z v).mp h) g (direct_integrable.mp g) x y

#print axioms direct_intrinsic
#print axioms represented_pos
#print axioms represented_neg
#print axioms positive
#print axioms negative
end AffineSquareCharts
