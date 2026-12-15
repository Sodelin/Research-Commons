import CofinalChartIntegral1705
set_option autoImplicit false
namespace NestedCofinalChartIntegral
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RelationalTail (Supply Late)
open OrdinaryTag (ordinary)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open CofinalChart (Chart forward inverse forward_inside)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {G H : Graph} {a b d e : Value} {f : Value→Value} {X U V : Point}

def restrict (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b) :
    Chart f d e :=
  ⟨h,
    (fun x y l p r=>c.weak_order x y (transV a' l) p (transV r b')),
    (fun x y l p r=>c.strict_order x y (transV a' l) p (transV r b')),
    (fun j hj=>by
      obtain ⟨k,hk,K⟩ := c.forward_modulus j hj
      exact ⟨k,hk,fun x y l p r=>K x y (transV a' l) p (transV r b')⟩),
    (fun j hj=>by
      obtain ⟨k,hk,K⟩ := c.inverse_modulus j hj
      exact ⟨k,hk,fun x y l r p=>K x y (transV a' l) (transV r b') p⟩)⟩


/-- Restricting the rational input window may change the representational
    point, but not either strict cut of its exact image. -/
theorem forward_alias (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b)
    (x : Inside d e X) (y : Inside a b X) :
    CutHost.Same (forward (restrict c a' h b') X x) (forward c X y) := by
  let C := restrict c a' h b'
  have p := CofinalChart.image_ready C x
  have q := CofinalChart.image_ready c y
  have E := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨t,k,nk,z,l,r⟩ := IntrinsicPolynomialSubstitution.inside_supply h x n
      exact ⟨f t,f t,CofinalChart.image_late.mpr ⟨t,⟨k,nk,z,l,r⟩,rfl⟩,
        CofinalChart.image_late.mpr ⟨t,⟨k,nk,z,transV a' l,transV r b'⟩,rfl⟩,rfl⟩))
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
  have io := c.weak_order a d (refl _) a' (transV (weak h) b')
  have jo := c.weak_order e b (transV a' (weak h)) b' (refl _)
  have ij := c.strict_order d e a' h b'
  have g' := (IntrinsicNamedAddition.restrict g io ij jo).1
  let x := forward_inside C l
  let y := forward_inside C r
  have first := CofinalChartIntegral.forward_order_free_of C (fun _ _=>CofinalChartOrder.reflect C) h J s g' l r
  let x' := IntrinsicWindowTransport.inside_grow io jo x
  let y' := IntrinsicWindowTransport.inside_grow io jo y
  have second : Agree (intrinsic G x y) (intrinsic G x' y') :=
    IntrinsicWindowTransport.grow io jo (fun _ _ _ _ z=>z) g' g x y
  have eX := pt_trans (forward_alias c a' (weak h) b' l (CofinalChart.inverse_inside c u)) (CofinalChart.onto c u)
  have eY := pt_trans (forward_alias c a' (weak h) b' r (CofinalChart.inverse_inside c v)) (CofinalChart.onto c v)
  have third := IntrinsicEndpointAliases.exact g x' y' u v eX eY
  exact NamedGraph.trans (intrinsic_ready g x' y').1
    (NamedGraph.trans (intrinsic_ready g' x y).1 first second) third

#print axioms restrict
#print axioms forward_alias
#print axioms rooted
end NestedCofinalChartIntegral
set_option autoImplicit false
namespace NestedCofinalChartEndpoint
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Inside)
open WindowSlope (le)
open CutAudit (lt)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open RelationalTail (Supply)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open CofinalChart (Chart inverse)
open SignedOrderCore
variable {G H : Graph} {a b d e : Value} {f : Value→Value} {U V : Point}

private theorem pt_trans {A B C : Point}
    (h : CutHost.Same A B) (e : CutHost.Same B C) : CutHost.Same A C :=
  fun p=>⟨(h p).1.trans (e p).1,(h p).2.trans (e p).2⟩

private theorem pt_sym {A B : Point} (p : CutHost.Same A B) : CutHost.Same B A :=
  fun q=>⟨(p q).1.symm,(p q).2.symm⟩

private theorem inside_alias {A B : Point} {u v : Value} (h : Inside u v A)
    (p : CutHost.Same A B) : Inside u v B :=
  ⟨fun q e=>(p q).1.mp (h.1 q e),fun q e=>(p q).2.mp (h.2 q e)⟩

theorem inverse_alias (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b)
    (g : Inside (f a) (f b) U) (l : Inside (f d) (f e) U) :
    CutHost.Same (inverse (NestedCofinalChartIntegral.restrict c a' h b') U l) (inverse c U g) := by
  let C := NestedCofinalChartIntegral.restrict c a' h b'
  have E := CofinalChart.inverse_inside C l
  have I := IntrinsicWindowTransport.inside_grow a' b' E
  have A := NestedCofinalChartIntegral.forward_alias c a' h b' E I
  exact CofinalChart.injective c I (CofinalChart.inverse_inside c g)
    (pt_trans (pt_sym A) (pt_trans (CofinalChart.onto C l) (pt_sym (CofinalChart.onto c g))))

theorem enclosure (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b)
    (g : Inside (f a) (f b) U) :
    Inside d e (inverse c U g) ↔ Inside (f d) (f e) U := by
  let C := NestedCofinalChartIntegral.restrict c a' h b'
  constructor
  · intro l
    exact inside_alias (CofinalChart.forward_inside C l)
      (pt_trans (NestedCofinalChartIntegral.forward_alias c a' h b' l (CofinalChart.inverse_inside c g))
        (CofinalChart.onto c g))
  · intro l
    exact inside_alias (CofinalChart.inverse_inside C l) (inverse_alias c a' h b' g l)

theorem target_local (c : Chart f a b) (a' : le a d) (h : lt d e) (b' : le e b)
    (J : MonotoneMeshBudget.Cofinal f H G d e) (s : Supply (ordinary H d e))
    (g : Integrates G (f a) (f b)) (u : Inside (f a) (f b) U) (v : Inside (f a) (f b) V)
    (l : Inside (f d) (f e) U) (r : Inside (f d) (f e) V) :
    Agree (intrinsic H ((enclosure c a' (weak h) b' u).mpr l) ((enclosure c a' (weak h) b' v).mpr r))
      (intrinsic G u v) :=
  NestedCofinalChartIntegral.rooted c a' h b' J s g u v
    ((enclosure c a' (weak h) b' u).mpr l) ((enclosure c a' (weak h) b' v).mpr r)

#print axioms inverse_alias
#print axioms enclosure
#print axioms target_local
end NestedCofinalChartEndpoint
