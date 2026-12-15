import SignedControlIntegral1810
set_option autoImplicit false
namespace MixedJacobianIntegral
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

def Jacobian (d : Value→Value) (t u v : Value) := Same v (mul (d t) u)
def flat (f g d e : Value→Value) (G : Graph) : Graph :=
  RelPull (fun x=>g (f x)) (Weight f (Jacobian d) (Jacobian e)) G

theorem legal {f g d e : Value→Value} {a b : Value} {G : Graph}
    (F : DecreasingCofinalChart.Chart f a b) (H : CofinalChart.Chart g (f b) (f a))
    (t v : Value) (at' : le a t) (tb : le t b) :
    Pull f d (Pull g e G) t v ↔ flat f g d e G t v := by
  apply RelationalPullComposition.tag_at (f:=f) (g:=g) (W:=Jacobian d) (V:=Jacobian e) (G:=G)
  intro y hy
  have left := F.weak_order t b at' tb (refl _)
  have right := F.weak_order a t (refl _) at' tb
  have yl := transV left (Spike.Stack.asle hy)
  have yr := transV (Spike.Stack.asle hy.symm) right
  exact anti (H.weak_order (f t) y left (Spike.Stack.asle hy) yr)
    (H.weak_order y (f t) yl (Spike.Stack.asle hy.symm) right)

private theorem ready {G : Graph} {a b : Value} {X Y : Point} (p : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) : CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (atom 0)) p x y

theorem rooted {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : DecreasingCofinalChart.Chart f a b) (H : CofinalChart.Chart g (f b) (f a))
    (p : Control f S d a b M C) (q : Control g T e (f b) (f a) N B) (ab : lt a b) {G : Graph}
    (g0 : Integrates G (g (f b)) (g (f a)))
    (mid : Dense (Pull g e G) (f b) (f a)) (src : Dense (Pull f d (Pull g e G)) a b)
    {U V : Point} (u : Inside (g (f b)) (g (f a)) U) (v : Inside (g (f b)) (g (f a)) V) :
    let l := CofinalChart.inverse_inside H u
    let r := CofinalChart.inverse_inside H v
    Integrates (flat f g d e G) a b ∧
    Agree (intrinsic (flat f g d e G) (DecreasingCofinalChart.inverse_inside F l) (DecreasingCofinalChart.inverse_inside F r))
      (intrinsic G u v) := by
  let l := CofinalChart.inverse_inside H u
  let r := CofinalChart.inverse_inside H v
  let x := DecreasingCofinalChart.inverse_inside F l
  let y := DecreasingCofinalChart.inverse_inside F r
  have fab := F.strict_order a b (refl _) ab (refl _)
  let geo := CofinalChartIntegral.geometry H
  have g1 := (SecantControlIntegral.rational_recover q fab geo g0 mid).1
  have g2 := SignedControlIntegral.integrable F p ab g1 src
  have E := legal (d:=d) (e:=e) (G:=G) F H
  have g3 := (RelationalPullComposition.integral_local E g2).1
  have A := IntrinsicWindowTransport.grow (refl _) (refl _)
    (fun t v h w=>(E t v h w).mpr) g3 g2 x y
  have K := SignedControlIntegral.rooted F p ab g1 src l r
  have L := CofinalChartIntegral.rooted_order_free H fab (SecantControlIntegral.automatic_budget q geo g0)
    (OrdinaryTag.supply.mpr ⟨fab,mid⟩) g0 u v
  exact ⟨g3,NamedGraph.trans (ready g1 l r).1 (NamedGraph.trans (ready g2 x y).1 A K) L⟩

#print axioms legal
#print axioms rooted
end MixedJacobianIntegral

