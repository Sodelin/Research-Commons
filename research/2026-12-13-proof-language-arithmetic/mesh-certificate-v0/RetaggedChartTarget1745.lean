import UniformTagReplacement1745
set_option autoImplicit false
namespace RetaggedChartTarget
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open CofinalMeshBudget (Geometry)
open CofinalChart (Chart inverse_inside forward_inside)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open UniformTagReplacement (CrossMod)
variable {a b : Value} {f : Value→Value} {A B C : Graph}

/-- A new target may use unrelated legal tags. Its ordinates need only
    converge to the same cross-profile on shrinking actual cells. -/
theorem ordinary_exact (F : Geometry f a b) (ab : lt a b)
    (P : FlexibleMeshBudget.Cofinal f A B a b) (M : CrossMod B C (f a) (f b))
    (D : Dense B (f a) (f b)) (S : Supply (ordinary A a b))
    (T : Integrates C (f a) (f b)) :
    Integrates A a b ∧ Agree (ordinary A a b) (ordinary C (f a) (f b)) := by
  have h := F.1.2 a b (SignedOrderCore.refl _) ab (SignedOrderCore.refl _)
  have V := UniformTagReplacement.exact h M D T
  have K := FlexibleMeshBudget.recover F P ab S V.1
  exact ⟨K.1,NamedGraph.trans V.1.1 K.2 V.2⟩

theorem rooted_exact (F : Chart f a b) (ab : lt a b)
    (P : FlexibleMeshBudget.Cofinal f A B a b) (M : CrossMod B C (f a) (f b))
    (D : Dense B (f a) (f b)) (S : Supply (ordinary A a b))
    (T : Integrates C (f a) (f b)) {U V : Point}
    (x : Inside (f a) (f b) U) (y : Inside (f a) (f b) V) :
    Agree (intrinsic A (inverse_inside F x) (inverse_inside F y)) (intrinsic C x y) := by
  have h := F.strict_order _ _ (SignedOrderCore.refl _) ab (SignedOrderCore.refl _)
  have B' := (UniformTagReplacement.exact h M D T).1
  have I := FlexibleChartIntegral.rooted_order_free F ab P S B' x y
  have J := UniformTagReplacement.intrinsic_exact h M D T x y
  have S' := (IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left (f a))
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left (f a))
      (MovingWindow.atom 0)) B' x y).1
  exact NamedGraph.trans S' I J

#print axioms ordinary_exact
#print axioms rooted_exact
end RetaggedChartTarget
