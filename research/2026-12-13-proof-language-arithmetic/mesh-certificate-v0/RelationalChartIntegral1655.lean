import ExpandingChartTagSupport1655
import NestedChartEndpoint
set_option autoImplicit false
namespace RelationalChartIntegral
open ExpandingChart (Chart)
open ExpandingChartTagSupport (RelPull RelPreimageDense relational_density)
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Inside)
open WindowSlope (le)
open CutAudit (lt)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open SignedOrderCore
variable {G : Graph} {a b d e : Value} {f : Value→Value} {W : Value→Value→Value→Prop} {U V : Point}

/-- Direction-free local transport with a relational ordinate rule.
    No source readout or particular local mesh is supplied: density of
    extendible legal tags yields exactly the source supply needed. -/
theorem readout (c : Chart f a b) (a' : le a d) (h : lt d e) (b' : le e b)
    (J : MonotoneMeshBudget.Cofinal f (RelPull f W G) G d e)
    (support : RelPreimageDense f W G d e)
    (g : Integrates G (f a) (f b)) (u : Inside (f a) (f b) U) (v : Inside (f a) (f b) V)
    (l : Inside (f d) (f e) U) (r : Inside (f d) (f e) V) :
    Agree (intrinsic (RelPull f W G)
      ((NestedChartEndpoint.enclosure c a' (weak h) b' u).mpr l)
      ((NestedChartEndpoint.enclosure c a' (weak h) b' v).mpr r))
      (intrinsic G u v) :=
  NestedChartEndpoint.target_local c a' h b' J (OrdinaryTag.supply.mpr ⟨h,relational_density.mpr support⟩)
    g u v l r

#print axioms readout
end RelationalChartIntegral
