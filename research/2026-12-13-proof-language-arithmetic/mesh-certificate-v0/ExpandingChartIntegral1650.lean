import ExpandingChartInverse
import ExpandingChartOrder
import NamedMonotoneTransport1615
import RootedSquareSubstitution
set_option autoImplicit false
namespace ExpandingChartIntegral
open ExpandingChart (Chart forward inverse forward_inside preserves inverse_inside)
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
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
variable {a b x y : Value} {f : Value→Value} {X Y U V : Point} {G H : Graph}

theorem follows (c : Chart f a b) (h : Inside a b X) :
    NamedMonotoneTransport.FollowsOn a b f X (forward c X h) := by
  intro n
  obtain ⟨i,e⟩ := RepresentedAffinePullCut.eventually_guess
    (ExpandingChart.image_ready c h).1 (ExpandingChart.forward_guess c h) n
  exact ⟨i,fun x w ax xb=>e _ (ExpandingChart.image_late.mpr
    ⟨x,NamedWindowTransfer.from_late w ⟨ax,xb⟩,rfl⟩)⟩

theorem follows_span (c : Chart f a b) (h : Inside a b X) (w : Inside a b Y) (g : less X Y) :
    Span (f a) (f b) (forward c X h) (forward c Y w) :=
  ⟨(forward_inside c h).1,preserves c h w g,(forward_inside c w).2⟩

theorem local_budget (c : Chart f a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (ax : le a x) (_xy : lt x y) (yb : le y b) :
    MonotoneMeshBudget.Geometry f x y c.D ∧ MonotoneMeshBudget.Cofinal f H G x y := by
  refine ⟨⟨c.geometry.1,?_,?_,?_⟩,?_⟩
  · intro p q xp pq qy
    exact c.geometry.2.1 p q (transV ax xp) pq (transV qy yb)
  · intro p q xp pq qy
    exact c.geometry.2.2.1 p q (transV ax xp) pq (transV qy yb)
  · intro j p q hj xp pq qy
    exact c.geometry.2.2.2 j p q hj (transV ax xp) pq (transV qy yb)
  · intro m hm
    obtain ⟨k,h,e⟩ := J m hm
    exact ⟨k,h,fun p q t v xp qy=>e p q t v (transV ax xp) (transV qy yb)⟩

theorem strict (c : Chart f a b) (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (h : Inside a b X) (w : Inside a b Y) (p : less X Y) :
    Agree (readings H a b X Y) (readings G (f a) (f b) (forward c X h) (forward c Y w)) := by
  have src := (MonotoneMeshBudget.recover c.geometry J ab s g).1
  have srcSpan : Span a b X Y := ⟨h.1,p,w.2⟩
  have maps (x y : Value) (ax : le a x) (xy : lt x y) (yb : le y b) :
      le (f a) (f x) ∧ lt (f x) (f y) ∧ le (f y) (f b) :=
    ⟨c.geometry.2.1 _ _ (refl _) ax (transV (weak xy) yb),
      c.geometry.2.2.1 _ _ ax xy yb,
      c.geometry.2.1 _ _ (transV ax (weak xy)) yb (refl _)⟩
  apply NamedMonotoneTransport.exact f src g srcSpan (follows_span c h w p)
    (follows c h) (follows c w) maps
  intro x y ax xy yb
  obtain ⟨F,T⟩ := maps x y ax xy yb
  have g' := (IntrinsicNamedAddition.restrict g F T.1 T.2).1
  have s' := (IntrinsicNamedAddition.restrict src ax xy yb).1.1
  have l := local_budget c J ax xy yb
  exact (MonotoneMeshBudget.recover l.1 l.2 xy s' g').2

theorem rooted_strict (c : Chart f a b) (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (h : Inside (f a) (f b) U) (w : Inside (f a) (f b) V)
    (p : less U V) :
    Agree (readings H a b (inverse c U h) (inverse c V w)) (readings G (f a) (f b) U V) := by
  have l := inverse_inside c h
  have r := inverse_inside c w
  have u := (ExpandingChartOrder.inverse_order c h w).mpr p
  have t := follows_span c l r u
  exact NamedGraph.trans (WindowRate.restriction g.1 g.2 t).1 (strict c ab J s g l r u)
    (PrefixDeterminesIntegral.aliases g t (ExpandingChart.onto c h) (ExpandingChart.onto c w))

#print axioms follows
#print axioms follows_span
#print axioms local_budget
#print axioms strict
#print axioms rooted_strict
end ExpandingChartIntegral
