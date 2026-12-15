import MixedJacobianIntegral1810
set_option autoImplicit false
namespace ReversedJacobianIntegral
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open MovingWindow (atom)
open RealLinear (mul)
open PolynomialWidth (Pull)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open CutHost (Point)
open ClosureTag (Inside)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open SignedOrderCore
open Spike.Stack (transV)
open SecantProduct (Control)
open ExpandingChartTagSupport (RelPull)
open RelationalPullComposition (Weight)

open MixedJacobianIntegral (Jacobian flat)
private theorem ready {G : Graph} {a b : Value} {X Y : Point} (p : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) : CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (atom 0)) p x y


theorem legal_double {f g d e : Value→Value} {a b : Value} {G : Graph}
    (F : DecreasingCofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f b) (f a))
    (t v : Value) (at' : le a t) (tb : le t b) :
    Pull f d (Pull g e G) t v ↔ flat f g d e G t v := by
  apply RelationalPullComposition.tag_at (f:=f) (g:=g) (W:=Jacobian d) (V:=Jacobian e) (G:=G)
  intro y hy
  have left := F.weak_order t b at' tb (refl _)
  have right := F.weak_order a t (refl _) at' tb
  have yl := transV left (Spike.Stack.asle hy)
  have yr := transV (Spike.Stack.asle hy.symm) right
  exact anti (H.weak_order y (f t) yl (Spike.Stack.asle hy.symm) right)
    (H.weak_order (f t) y left (Spike.Stack.asle hy) yr)

theorem rooted_double {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : DecreasingCofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f b) (f a))
    (p : Control f S d a b M C) (q : Control g T e (f b) (f a) N B) (ab : lt a b) {G : Graph}
    (g0 : Integrates G (g (f a)) (g (f b)))
    (mid : Dense (Pull g e G) (f b) (f a)) (src : Dense (Pull f d (Pull g e G)) a b)
    {U V : Point} (u : Inside (g (f a)) (g (f b)) U) (v : Inside (g (f a)) (g (f b)) V) :
    let l := DecreasingCofinalChart.inverse_inside H u
    let r := DecreasingCofinalChart.inverse_inside H v
    Integrates (flat f g d e G) a b ∧
    Agree (intrinsic (flat f g d e G) (DecreasingCofinalChart.inverse_inside F l) (DecreasingCofinalChart.inverse_inside F r))
      (intrinsic G u v) := by
  let l := DecreasingCofinalChart.inverse_inside H u
  let r := DecreasingCofinalChart.inverse_inside H v
  let x := DecreasingCofinalChart.inverse_inside F l
  let y := DecreasingCofinalChart.inverse_inside F r
  have fab := F.strict_order a b (refl _) ab (refl _)
  have g1 := SignedControlIntegral.integrable H q fab g0 mid
  have g2 := SignedControlIntegral.integrable F p ab g1 src
  have E := legal_double (d:=d) (e:=e) (G:=G) F H
  have g3 := (RelationalPullComposition.integral_local E g2).1
  have A := IntrinsicWindowTransport.grow (refl _) (refl _)
    (fun t v h w=>(E t v h w).mpr) g3 g2 x y
  have K := SignedControlIntegral.rooted F p ab g1 src l r
  have L := SignedControlIntegral.rooted H q fab g0 mid u v
  exact ⟨g3,NamedGraph.trans (ready g1 l r).1 (NamedGraph.trans (ready g2 x y).1 A K) L⟩

theorem legal_up_then_down {f g d e : Value→Value} {a b : Value} {G : Graph}
    (F : CofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f a) (f b))
    (t v : Value) (at' : le a t) (tb : le t b) :
    Pull f d (Pull g e G) t v ↔ flat f g d e G t v := by
  apply RelationalPullComposition.tag_at (f:=f) (g:=g) (W:=Jacobian d) (V:=Jacobian e) (G:=G)
  intro y hy
  have left := F.weak_order a t (refl _) at' tb
  have right := F.weak_order t b at' tb (refl _)
  have yl := transV left (Spike.Stack.asle hy)
  have yr := transV (Spike.Stack.asle hy.symm) right
  exact anti (H.weak_order y (f t) yl (Spike.Stack.asle hy.symm) right)
    (H.weak_order (f t) y left (Spike.Stack.asle hy) yr)

theorem rooted_up_then_down {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : CofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f a) (f b))
    (p : Control f S d a b M C) (q : Control g T e (f a) (f b) N B) (ab : lt a b) {G : Graph}
    (g0 : Integrates G (g (f b)) (g (f a)))
    (mid : Dense (Pull g e G) (f a) (f b)) (src : Dense (Pull f d (Pull g e G)) a b)
    {U V : Point} (u : Inside (g (f b)) (g (f a)) U) (v : Inside (g (f b)) (g (f a)) V) :
    let l := DecreasingCofinalChart.inverse_inside H u
    let r := DecreasingCofinalChart.inverse_inside H v
    Integrates (flat f g d e G) a b ∧
    Agree (intrinsic (flat f g d e G) (CofinalChart.inverse_inside F l) (CofinalChart.inverse_inside F r))
      (intrinsic G u v) := by
  let l := DecreasingCofinalChart.inverse_inside H u
  let r := DecreasingCofinalChart.inverse_inside H v
  let x := CofinalChart.inverse_inside F l
  let y := CofinalChart.inverse_inside F r
  have fab := F.strict_order a b (refl _) ab (refl _)
  have g1 := SignedControlIntegral.integrable H q fab g0 mid
  let geo := CofinalChartIntegral.geometry F
  have g2 := (SecantControlIntegral.rational_recover p ab geo g1 src).1
  have E := legal_up_then_down (d:=d) (e:=e) (G:=G) F H
  have g3 := (RelationalPullComposition.integral_local E g2).1
  have A := IntrinsicWindowTransport.grow (refl _) (refl _)
    (fun t v h w=>(E t v h w).mpr) g3 g2 x y
  have K := CofinalChartIntegral.rooted_order_free F ab (SecantControlIntegral.automatic_budget p geo g1)
    (OrdinaryTag.supply.mpr ⟨ab,src⟩) g1 l r
  have L := SignedControlIntegral.rooted H q fab g0 mid u v
  exact ⟨g3,NamedGraph.trans (ready g1 l r).1 (NamedGraph.trans (ready g2 x y).1 A K) L⟩

#print axioms legal_double
#print axioms rooted_double
#print axioms legal_up_then_down
#print axioms rooted_up_then_down
end ReversedJacobianIntegral

