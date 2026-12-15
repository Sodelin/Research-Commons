import NestedChartIntegral
set_option autoImplicit false
namespace NestedChartEndpoint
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
open ExpandingChart (Chart inverse)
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
    CutHost.Same (inverse (NestedChartIntegral.restrict c a' h b') U l) (inverse c U g) := by
  let C := NestedChartIntegral.restrict c a' h b'
  have E := ExpandingChart.inverse_inside C l
  have I := IntrinsicWindowTransport.inside_grow a' b' E
  have A := NestedChartIntegral.forward_alias c a' h b' E I
  exact ExpandingChart.injective c I (ExpandingChart.inverse_inside c g)
    (pt_trans (pt_sym A) (pt_trans (ExpandingChart.onto C l) (pt_sym (ExpandingChart.onto c g))))

theorem enclosure (c : Chart f a b) (a' : le a d) (h : le d e) (b' : le e b)
    (g : Inside (f a) (f b) U) :
    Inside d e (inverse c U g) ↔ Inside (f d) (f e) U := by
  let C := NestedChartIntegral.restrict c a' h b'
  constructor
  · intro l
    exact inside_alias (ExpandingChart.forward_inside C l)
      (pt_trans (NestedChartIntegral.forward_alias c a' h b' l (ExpandingChart.inverse_inside c g))
        (ExpandingChart.onto c g))
  · intro l
    exact inside_alias (ExpandingChart.inverse_inside C l) (inverse_alias c a' h b' g l)

theorem target_local (c : Chart f a b) (a' : le a d) (h : lt d e) (b' : le e b)
    (J : MonotoneMeshBudget.Cofinal f H G d e) (s : Supply (ordinary H d e))
    (g : Integrates G (f a) (f b)) (u : Inside (f a) (f b) U) (v : Inside (f a) (f b) V)
    (l : Inside (f d) (f e) U) (r : Inside (f d) (f e) V) :
    Agree (intrinsic H ((enclosure c a' (weak h) b' u).mpr l) ((enclosure c a' (weak h) b' v).mpr r))
      (intrinsic G u v) :=
  NestedChartIntegral.rooted c a' h b' J s g u v
    ((enclosure c a' (weak h) b' u).mpr l) ((enclosure c a' (weak h) b' v).mpr r)

#print axioms inverse_alias
#print axioms enclosure
#print axioms target_local
end NestedChartEndpoint
