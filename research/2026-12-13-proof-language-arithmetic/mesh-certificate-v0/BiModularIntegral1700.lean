import BiModularComposition1700
import BiModularChartOrder
set_option autoImplicit false
namespace BiModularIntegral
open BiModularChart (Chart forward forward_inside preserves)
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point less)
open ClosureTag (Inside)
open CutAudit (lt)
open WindowSlope (le)
open RealWindow (Span readings)
open RelationalTail (Supply)
open NamedGraph (Agree)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open SignedOrderCore
open Spike.Stack (transV)
variable {a b x y : Value} {f : Value→Value} {X Y : Point} {G H : Graph}

theorem follows (c : Chart f a b) (h : Inside a b X) :
    NamedMonotoneTransport.FollowsOn a b f X (forward c X h) := by
  intro n
  obtain ⟨i,e⟩ := RepresentedAffinePullCut.eventually_guess
    (BiModularChart.image_ready c h).1 (BiModularChart.forward_guess c h) n
  exact ⟨i,fun x w ax xb=>e _ (BiModularChart.image_late.mpr
    ⟨x,NamedWindowTransfer.from_late w ⟨ax,xb⟩,rfl⟩)⟩

theorem strict (c : Chart f a b) (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (h : Inside a b X) (w : Inside a b Y) (p : less X Y) :
    Agree (readings H a b X Y) (readings G (f a) (f b) (forward c X h) (forward c Y w)) := by
  have src := (MonotoneMeshBudget.recover c.geometry J ab s g).1
  have aSpan : Span a b X Y := ⟨h.1,p,w.2⟩
  have bSpan : Span (f a) (f b) (forward c X h) (forward c Y w) :=
    ⟨(forward_inside c h).1,preserves c h w p,(forward_inside c w).2⟩
  have maps (x y : Value) (ax : le a x) (xy : lt x y) (yb : le y b) :
      le (f a) (f x) ∧ lt (f x) (f y) ∧ le (f y) (f b) :=
    ⟨c.geometry.2.1 _ _ (refl _) ax (transV (weak xy) yb),
      c.geometry.2.2.1 _ _ ax xy yb,
      c.geometry.2.1 _ _ (transV ax (weak xy)) yb (refl _)⟩
  apply NamedMonotoneTransport.exact f src g aSpan bSpan (follows c h) (follows c w) maps
  intro x y ax xy yb
  obtain ⟨F,T⟩ := maps x y ax xy yb
  have g' := (IntrinsicNamedAddition.restrict g F T.1 T.2).1
  have s' := (IntrinsicNamedAddition.restrict src ax xy yb).1.1
  have geo : MonotoneMeshBudget.Geometry f x y c.D :=
    ⟨c.geometry.1,
      fun p q xp pq qy=>c.geometry.2.1 p q (transV ax xp) pq (transV qy yb),
      fun p q xp pq qy=>c.geometry.2.2.1 p q (transV ax xp) pq (transV qy yb),
      fun k p q hk xp pq qy=>c.geometry.2.2.2 k p q hk (transV ax xp) pq (transV qy yb)⟩
  have budget : MonotoneMeshBudget.Cofinal f H G x y := by
    intro m hm
    obtain ⟨k,h,e⟩ := J m hm
    exact ⟨k,h,fun p q t v xp qy=>e p q t v (transV ax xp) (transV qy yb)⟩
  exact (MonotoneMeshBudget.recover geo budget xy s' g').2

open IntrinsicDirectedAnchor (intrinsic)
open BiModularChart (inverse inverse_inside)
variable {U V : Point}

def OrderFaithful (c : Chart f a b) :=
  ∀ (P Q : Point) (h : Inside a b P) (w : Inside a b Q),
    less (forward c P h) (forward c Q w) → less P Q

theorem inverse_order_of (c : Chart f a b) (O : OrderFaithful c)
    (h : Inside (f a) (f b) U) (w : Inside (f a) (f b) V) :
    less (inverse c U h) (inverse c V w) ↔ less U V :=
  (Iff.intro (O _ _ (inverse_inside c h) (inverse_inside c w))
    (preserves c (inverse_inside c h) (inverse_inside c w))).symm.trans
    (AffineOrderIsomorphism.less_congr (BiModularChart.onto c h) (BiModularChart.onto c w))

theorem forward_order_free_of (c : Chart f a b) (O : OrderFaithful c)
    (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (h : Inside a b X) (w : Inside a b Y) :
    Agree (intrinsic H h w) (intrinsic G (forward_inside c h) (forward_inside c w)) := by
  have src := (MonotoneMeshBudget.recover c.geometry J ab s g).1
  exact IntrinsicChartIntegral.from_strict src g h w (forward_inside c h) (forward_inside c w)
    ⟨preserves c h w,O _ _ h w⟩ ⟨preserves c w h,O _ _ w h⟩
    (strict c ab J s g h w) (strict c ab J s g w h)

theorem rooted_order_free_of (c : Chart f a b) (O : OrderFaithful c)
    (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (h : Inside (f a) (f b) U) (w : Inside (f a) (f b) V) :
    Agree (intrinsic H (inverse_inside c h) (inverse_inside c w)) (intrinsic G h w) := by
  have l := inverse_inside c h
  have r := inverse_inside c w
  let p := forward_inside c l
  let q := forward_inside c r
  have J' := forward_order_free_of c O ab J s g l r
  have E := IntrinsicEndpointAliases.exact g p q h w (BiModularChart.onto c h) (BiModularChart.onto c w)
  have R := IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left (f a))
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left (f a)) (MovingWindow.atom 0)) g p q
  exact NamedGraph.trans R.1 J' E

/-- Inverse-modulus charts retain intrinsic, orientation-free agreement;
    no extra order hypothesis is required. -/
theorem rooted_order_free (c : Chart f a b)
    (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (h : Inside (f a) (f b) U) (w : Inside (f a) (f b) V) :
    Agree (intrinsic H (inverse_inside c h) (inverse_inside c w)) (intrinsic G h w) :=
  rooted_order_free_of c (fun _ _=>BiModularChartOrder.reflect c) ab J s g h w

#print axioms rooted_order_free
#print axioms inverse_order_of
#print axioms forward_order_free_of
#print axioms rooted_order_free_of
#print axioms follows
#print axioms strict
end BiModularIntegral
