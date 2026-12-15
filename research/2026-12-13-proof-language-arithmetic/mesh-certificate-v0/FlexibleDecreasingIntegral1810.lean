import ReflectedIntegral1710
import UniformTagReplacement1745
set_option autoImplicit false
namespace FlexibleDecreasingIntegral
open DecreasingCofinalChart (Chart increasing forward forward_inside inverse inverse_inside)
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point)
open CutAudit (lt)
open OrientedCut (neg involution)
open CircleCover (reflect)
open NamedGraph (Agree)
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open MovingWindow (atom)
variable {A G : Graph} {a b : Value} {f : Value→Value} {X Y U V : Point}

private theorem ready {G : Graph} {a b : Value} {X Y : Point} (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) :
    CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (atom 0)) g x y

private theorem double_reflect (A : Point) : CutHost.Same (reflect (reflect A)) A := by
  intro t
  change (A.L (neg (neg t)) ↔ A.L t) ∧ (A.U (neg (neg t)) ↔ A.U t)
  rw [involution]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem cast {a b c d : Value} {X Y : Point} (p : a=c) (q : b=d)
    (x : Inside a b X) (y : Inside a b Y) :
    intrinsic G x y=intrinsic G (p ▸ q ▸ x) (p ▸ q ▸ y) := by cases p; cases q; rfl

/-- A decreasing chart still transfers the intrinsic integral without
    choosing an endpoint order. The reflected target graph already carries
    the sign of the coordinate reversal. -/
theorem rooted (c : Chart f a b) (ab : lt a b)
    (J : FlexibleMeshBudget.Cofinal (fun t=>neg (f t)) A (ReflectedIntegral.graph G) a b)
    (s : Supply (ordinary A a b)) (g : Integrates G (f b) (f a))
    (u : Inside (f b) (f a) U) (v : Inside (f b) (f a) V) :
    Agree (intrinsic A (inverse_inside c u) (inverse_inside c v)) (intrinsic G u v) := by
  let l := DecreasingCofinalChart.reflect_inside u
  let r := DecreasingCofinalChart.reflect_inside v
  have back : Integrates G (neg (neg (f b))) (neg (neg (f a))) := by rw [involution,involution]; exact g
  have reflected := ReflectedIntegral.integrates back
  have first := FlexibleChartIntegral.rooted_order_free (increasing c) ab J s reflected l r
  have second := ReflectedIntegral.exact back l r
  let l' := DecreasingCofinalChart.reflect_inside l
  let r' := DecreasingCofinalChart.reflect_inside r
  let x : Inside (f b) (f a) (reflect (reflect U)) := involution (f b) ▸ involution (f a) ▸ l'
  let y : Inside (f b) (f a) (reflect (reflect V)) := involution (f b) ▸ involution (f a) ▸ r'
  have P : Agree (intrinsic (ReflectedIntegral.graph G) l r) (intrinsic G x y) := by
    unfold x y
    rw [←cast (involution (f b)) (involution (f a)) l' r']
    exact second
  have final := IntrinsicEndpointAliases.exact g x y u v (double_reflect U) (double_reflect V)
  exact NamedGraph.trans (ready g x y).1
    (NamedGraph.trans (ready reflected l r).1 first P) final

open RationalDensity (Dense)
open UniformTagReplacement (CrossMod)
variable {B : Graph}

/-- The decreasing chart only sees the reflected intermediate graph.
    A different final tag graph with the same cross-profile suffices;
    no integral for the intermediate graph is assumed independently. -/
theorem retagged (c : Chart f a b) (ab : lt a b)
    (J : FlexibleMeshBudget.Cofinal (fun t=>neg (f t)) A (ReflectedIntegral.graph B) a b)
    (s : Supply (ordinary A a b)) (g : Integrates G (f b) (f a))
    (D : Dense B (f b) (f a)) (M : CrossMod B G (f b) (f a))
    (u : Inside (f b) (f a) U) (v : Inside (f b) (f a) V) :
    Agree (intrinsic A (inverse_inside c u) (inverse_inside c v)) (intrinsic G u v) := by
  have h := c.strict_order a b (SignedOrderCore.refl _) ab (SignedOrderCore.refl _)
  have b' := (UniformTagReplacement.exact h M D g).1
  exact NamedGraph.trans (ready b' u v).1 (rooted c ab J s b' u v)
    (UniformTagReplacement.intrinsic_exact h M D g u v)

theorem source_integrates (c : Chart f a b) (ab : lt a b)
    (J : FlexibleMeshBudget.Cofinal (fun t=>neg (f t)) A (ReflectedIntegral.graph G) a b)
    (s : Supply (ordinary A a b)) (g : Integrates G (f b) (f a)) :
    Integrates A a b := by
  have back : Integrates G (neg (neg (f b))) (neg (neg (f a))) := by rw [involution,involution]; exact g
  exact (FlexibleMeshBudget.recover (CofinalChartIntegral.geometry (increasing c)) J ab s
    (ReflectedIntegral.integrates back)).1

#print axioms rooted
#print axioms retagged
#print axioms source_integrates
end FlexibleDecreasingIntegral
