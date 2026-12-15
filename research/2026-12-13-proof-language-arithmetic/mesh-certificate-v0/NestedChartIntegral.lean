import IntrinsicChartIntegral
set_option autoImplicit false
namespace NestedChartIntegral
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RelationalTail (Supply Late)
open OrdinaryTag (ordinary)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ExpandingChart (Chart forward inverse forward_inside)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {G H : Graph} {a b d e : Value} {f : Value→Value} {X U V : Point}

def restrict (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b) :
    Chart f d e :=
  ⟨h,c.D,⟨c.geometry.1,
      fun x y l q r=>c.geometry.2.1 x y (transV a' l) q (transV r b'),
      fun x y l q r=>c.geometry.2.2.1 x y (transV a' l) q (transV r b'),
      fun j x y hj l q r=>c.geometry.2.2.2 j x y hj (transV a' l) q (transV r b')⟩,
    fun j x y hj l r q=>c.stretch j x y hj (transV a' l) (transV r b') q⟩

/-- Restricting the rational input window may change the representational
    point, but not either strict cut of its exact image. -/
theorem forward_alias (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b)
    (x : Inside d e X) (y : Inside a b X) :
    CutHost.Same (forward (restrict c a' h b') X x) (forward c X y) := by
  let C := restrict c a' h b'
  have p := ExpandingChart.image_ready C x
  have q := ExpandingChart.image_ready c y
  have E := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨t,k,nk,z,l,r⟩ := IntrinsicPolynomialSubstitution.inside_supply h x n
      exact ⟨f t,f t,ExpandingChart.image_late.mpr ⟨t,⟨k,nk,z,l,r⟩,rfl⟩,
        ExpandingChart.image_late.mpr ⟨t,⟨k,nk,z,transV a' l,transV r b'⟩,rfl⟩,rfl⟩))
  exact FixedSorted.both p.1 q.1 E

private theorem pt_trans {A B C : Point}
    (h : CutHost.Same A B) (e : CutHost.Same B C) : CutHost.Same A C :=
  fun p=>⟨(h p).1.trans (e p).1,(h p).2.trans (e p).2⟩

private theorem intrinsic_ready {G : Graph} {a b : Value} {X Y : Point}
    (g : Integrates G a b) (x : Inside a b X) (y : Inside a b Y) :
    CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

/-- The source supply and mesh-error budget only cover the narrower source
    window. The represented target endpoints refer to the original global
    graph and the original global inverse points, not to a local recomputation. -/
theorem rooted (c : Chart f a b) (a' : le a d) (h : lt d e) (b' : le e b)
    (J : MonotoneMeshBudget.Cofinal f H G d e) (s : Supply (ordinary H d e))
    (g : Integrates G (f a) (f b))
    (u : Inside (f a) (f b) U) (v : Inside (f a) (f b) V)
    (l : Inside d e (inverse c U u)) (r : Inside d e (inverse c V v)) :
    Agree (intrinsic H l r) (intrinsic G u v) := by
  let C := restrict c a' (weak h) b'
  have io := c.geometry.2.1 a d (refl _) a' (transV (weak h) b')
  have jo := c.geometry.2.1 e b (transV a' (weak h)) b' (refl _)
  have ij := c.geometry.2.2.1 d e a' h b'
  have g' := (IntrinsicNamedAddition.restrict g io ij jo).1
  let x := forward_inside C l
  let y := forward_inside C r
  have first := IntrinsicChartIntegral.forward_order_free C h J s g' l r
  let x' := IntrinsicWindowTransport.inside_grow io jo x
  let y' := IntrinsicWindowTransport.inside_grow io jo y
  have second : Agree (intrinsic G x y) (intrinsic G x' y') :=
    IntrinsicWindowTransport.grow io jo (fun _ _ _ _ z=>z) g' g x y
  have eX := pt_trans (forward_alias c a' (weak h) b' l (ExpandingChart.inverse_inside c u)) (ExpandingChart.onto c u)
  have eY := pt_trans (forward_alias c a' (weak h) b' r (ExpandingChart.inverse_inside c v)) (ExpandingChart.onto c v)
  have third := IntrinsicEndpointAliases.exact g x' y' u v eX eY
  exact NamedGraph.trans (intrinsic_ready g x' y').1
    (NamedGraph.trans (intrinsic_ready g' x y).1 first second) third

#print axioms restrict
#print axioms forward_alias
#print axioms rooted
end NestedChartIntegral
