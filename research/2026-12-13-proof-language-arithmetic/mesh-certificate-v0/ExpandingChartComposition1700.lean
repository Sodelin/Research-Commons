import RelationalChartIntegral1655
set_option autoImplicit false
namespace ExpandingChartComposition
open ModulusZone (Value)
open ExpandingChart (Chart forward forward_inside image image_late image_ready)
open CutHost (Point)
open ClosureTag (Inside)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep lower_cutoff)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {f g : Value→Value} {a b : Value} {X : Point}

theorem geom_compose {D E : Int} (F : MonotoneMeshBudget.Geometry f a b D)
    (G : MonotoneMeshBudget.Geometry g (f a) (f b) E) :
    MonotoneMeshBudget.Geometry (fun x=>g (f x)) a b (D*E) := by
  have edge (x y : Value) (ax : le a x) (xy : le x y) (yb : le y b) :
      le (f a) (f x) ∧ le (f y) (f b) :=
    ⟨F.2.1 a x (refl _) ax (transV xy yb),F.2.1 y b (transV ax xy) yb (refl _)⟩
  refine ⟨mulPos F.1 G.1,?_,?_,?_⟩
  · intro x y ax xy yb
    obtain ⟨fx,fy⟩ := edge x y ax xy yb
    exact G.2.1 _ _ fx (F.2.1 x y ax xy yb) fy
  · intro x y ax xy yb
    obtain ⟨fx,fy⟩ := edge x y ax (weak xy) yb
    exact G.2.2.1 _ _ fx (F.2.2.1 x y ax xy yb) fy
  · intro j x y hj ax xy yb H
    obtain ⟨fx,fy⟩ := edge x y ax (weak xy) yb
    have T := G.2.2.2 j _ _ hj fx (F.2.2.1 x y ax xy yb) fy H
    rw [slide]
    exact F.2.2.2 _ x y (mulPos G.1 hj) ax xy yb T

def compose (F : Chart f a b) (G : Chart g (f a) (f b)) : Chart (fun x=>g (f x)) a b := by
  refine ⟨F.ordered,F.D*G.D,geom_compose F.geometry G.geometry,?_⟩
  intro j x y hj ax yb H
  have xy := weak (RelationalTail.pos hj H)
  have fx := F.geometry.2.1 a x (refl _) ax (transV xy yb)
  have fy := F.geometry.2.1 y b (transV ax xy) yb (refl _)
  exact G.stretch j _ _ hj fx fy (F.stretch j x y hj ax yb H)

/-- One composed chart and two successive charts give the same two cuts
    at every represented endpoint. No point is recomputed or compared by
    selecting a rational representative. -/
theorem forward_alias (F : Chart f a b) (G : Chart g (f a) (f b)) (Xb : Inside a b X) :
    CutHost.Same (forward (compose F G) X Xb)
      (forward G (forward F X Xb) (forward_inside F Xb)) := by
  let Y := forward F X Xb
  let D := compose F G
  let p := image_ready D Xb
  let q := image_ready G (forward_inside F Xb)
  have E := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨i,K⟩ := ExpandingChartIntegral.follows F Xb n
      let m := i+n
      obtain ⟨t,k,mk,h,ax,xb⟩ := IntrinsicPolynomialSubstitution.inside_supply F.ordered Xb m
      have src : RelationalTail.Late (RealGrid.guess X) m t := ⟨k,mk,h⟩
      have ft := K t (lower_cutoff (Nat.le_add_right i n) src) ax xb
      have lt : le (f a) (f t) := F.geometry.2.1 a t (refl _) ax xb
      have rt : le (f t) (f b) := F.geometry.2.1 t b ax xb (refl _)
      exact ⟨g (f t),g (f t),image_late.mpr
        ⟨t,⟨k,Nat.le_trans (Nat.le_add_left n i) mk,h,ax,xb⟩,rfl⟩,
        image_late.mpr ⟨f t,NamedWindowTransfer.from_late ft ⟨lt,rt⟩,rfl⟩,rfl⟩))
  exact FixedSorted.both p.1 q.1 E

open RationalDensity (Graph)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open RelationalTail (Supply)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
variable {A B C : Graph} {Y : Point}

/-- Two checked transfers compose without a new cell budget for the
    composite. The proof uses the already-verified intermediate integral. -/
theorem integral (F : Chart f a b) (G : Chart g (f a) (f b)) (ab : lt a b)
    (JF : MonotoneMeshBudget.Cofinal f A B a b)
    (JG : MonotoneMeshBudget.Cofinal g B C (f a) (f b))
    (sa : Supply (ordinary A a b)) (sb : Supply (ordinary B (f a) (f b)))
    (c : Integrates C (g (f a)) (g (f b))) (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic A x y)
      (intrinsic C (forward_inside (compose F G) x) (forward_inside (compose F G) y)) := by
  have be := F.geometry.2.2.1 a b (refl _) ab (refl _)
  have b := (MonotoneMeshBudget.recover G.geometry JG be sb c).1
  have q := IntrinsicChartIntegral.forward_order_free F ab JF sa b x y
  have r := IntrinsicChartIntegral.forward_order_free G be JG sb c
    (forward_inside F x) (forward_inside F y)
  let l := forward_inside G (forward_inside F x)
  let u := forward_inside G (forward_inside F y)
  let d := forward_inside (compose F G) x
  let e := forward_inside (compose F G) y
  have EqLeft := forward_alias F G x
  have EqRight := forward_alias F G y
  have alias := IntrinsicEndpointAliases.exact c d e l u EqLeft EqRight
  have Bready := IntrinsicDirectedAnchor.ready (anchor_left (f a))
    (OneSidedTagObstruction.flat_integrates (anchor_left (f a)) (MovingWindow.atom 0)) b
    (forward_inside F x) (forward_inside F y)
  have Cready := IntrinsicDirectedAnchor.ready (anchor_left (g (f a)))
    (OneSidedTagObstruction.flat_integrates (anchor_left (g (f a))) (MovingWindow.atom 0)) c l u
  exact NamedGraph.trans Cready.1 (NamedGraph.trans Bready.1 q r) ⟨alias.2,alias.1⟩

#print axioms integral
#print axioms geom_compose
#print axioms compose
#print axioms forward_alias
end ExpandingChartComposition
