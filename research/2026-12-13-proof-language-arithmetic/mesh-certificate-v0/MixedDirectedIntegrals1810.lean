import FlexibleDecreasingIntegral1810
import ReverseCellSupport1740
import SignedChartComposition1805
set_option autoImplicit false
namespace MixedDirectedIntegrals
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open CutHost (Point)
open ClosureTag (Inside)
open OrientedCut (neg)
open NamedGraph (Agree)
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open MovingWindow (atom)
open SignedChartComposition (Up Down)
open SignedOrderCore
abbrev DInv := @DecreasingCofinalChart.inverse_inside
abbrev UInv := @CofinalChart.inverse_inside
abbrev Budget := FlexibleMeshBudget.Cofinal
abbrev Reflect := ReflectedIntegral.graph
variable {A B C : Graph} {a b : Value} {f g : Value→Value} {X Y : Point}

private theorem reads {B : Graph} {a b : Value} {X Y : Point} (G : Integrates B a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Supply (intrinsic B x y) :=
  (IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) (atom 0)) G x y).1

theorem down_down (F : Down f a b) (G : Down g (f b) (f a)) (ab : lt a b)
    (P : Budget (fun t=>neg (f t)) A (Reflect B) a b)
    (Q : Budget (fun t=>neg (g t)) B (Reflect C) (f b) (f a))
    (sa : Supply (ordinary A a b)) (sb : Supply (ordinary B (f b) (f a)))
    (T : Integrates C (g (f a)) (g (f b)))
    (x : Inside (g (f a)) (g (f b)) X) (y : Inside (g (f a)) (g (f b)) Y) :
    Agree (intrinsic A (DInv F (DInv G x)) (DInv F (DInv G y))) (intrinsic C x y) := by
  have bf := F.strict_order a b (refl _) ab (refl _)
  have S := FlexibleDecreasingIntegral.source_integrates G bf Q sb T
  have K := FlexibleDecreasingIntegral.rooted F ab P sa S (DInv G x) (DInv G y)
  have V := FlexibleDecreasingIntegral.rooted G bf Q sb T x y
  exact NamedGraph.trans (reads S (DInv G x) (DInv G y)) K V

theorem down_up (F : Down f a b) (G : Up g (f b) (f a)) (ab : lt a b)
    (P : Budget (fun t=>neg (f t)) A (Reflect B) a b)
    (Q : Budget g B C (f b) (f a))
    (sa : Supply (ordinary A a b)) (sb : Supply (ordinary B (f b) (f a)))
    (T : Integrates C (g (f b)) (g (f a)))
    (x : Inside (g (f b)) (g (f a)) X) (y : Inside (g (f b)) (g (f a)) Y) :
    Agree (intrinsic A (DInv F (UInv G x)) (DInv F (UInv G y))) (intrinsic C x y) := by
  have bf := F.strict_order a b (refl _) ab (refl _)
  have S := (FlexibleMeshBudget.recover (CofinalChartIntegral.geometry G) Q bf sb T).1
  have K := FlexibleDecreasingIntegral.rooted F ab P sa S (UInv G x) (UInv G y)
  have V := FlexibleChartIntegral.rooted_order_free G bf Q sb T x y
  exact NamedGraph.trans (reads S (UInv G x) (UInv G y)) K V

theorem up_down (F : Up f a b) (G : Down g (f a) (f b)) (ab : lt a b)
    (P : Budget f A B a b)
    (Q : Budget (fun t=>neg (g t)) B (Reflect C) (f a) (f b))
    (sa : Supply (ordinary A a b)) (sb : Supply (ordinary B (f a) (f b)))
    (T : Integrates C (g (f b)) (g (f a)))
    (x : Inside (g (f b)) (g (f a)) X) (y : Inside (g (f b)) (g (f a)) Y) :
    Agree (intrinsic A (UInv F (DInv G x)) (UInv F (DInv G y))) (intrinsic C x y) := by
  have bf := F.strict_order a b (refl _) ab (refl _)
  have S := FlexibleDecreasingIntegral.source_integrates G bf Q sb T
  have K := FlexibleChartIntegral.rooted_order_free F ab P sa S (DInv G x) (DInv G y)
  have V := FlexibleDecreasingIntegral.rooted G bf Q sb T x y
  exact NamedGraph.trans (reads S (DInv G x) (DInv G y)) K V

theorem reflected_repair_supply (F : Down f a b) (ab : lt a b)
    (Q : Budget (fun t=>neg (f t)) A (Reflect B) a b)
    (R : ReverseCellSupport.Repair (fun t=>neg (f t)) A (Reflect B) a b)
    (T : Integrates B (f b) (f a)) : Supply (ordinary A a b) := by
  have back : Integrates B (neg (neg (f b))) (neg (neg (f a))) := by
    rw [OrientedCut.involution,OrientedCut.involution]; exact T
  exact (ReverseCellSupport.repair_exact
    (CofinalChartIntegral.geometry (DecreasingCofinalChart.increasing F)) ab Q R
    (ReflectedIntegral.integrates back)).1.1

theorem down_down_repair (F : Down f a b) (G : Down g (f b) (f a)) (ab : lt a b)
    (P : Budget (fun t=>neg (f t)) A (Reflect B) a b)
    (Q : Budget (fun t=>neg (g t)) B (Reflect C) (f b) (f a))
    (R : ReverseCellSupport.Repair (fun t=>neg (g t)) B (Reflect C) (f b) (f a))
    (sa : Supply (ordinary A a b)) (T : Integrates C (g (f a)) (g (f b)))
    (x : Inside (g (f a)) (g (f b)) X) (y : Inside (g (f a)) (g (f b)) Y) :
    Agree (intrinsic A (DInv F (DInv G x)) (DInv F (DInv G y))) (intrinsic C x y) :=
  down_down F G ab P Q sa
    (reflected_repair_supply G (F.strict_order a b (refl _) ab (refl _)) Q R T) T x y

theorem down_up_repair (F : Down f a b) (G : Up g (f b) (f a)) (ab : lt a b)
    (P : Budget (fun t=>neg (f t)) A (Reflect B) a b)
    (Q : Budget g B C (f b) (f a))
    (R : ReverseCellSupport.Repair g B C (f b) (f a))
    (sa : Supply (ordinary A a b)) (T : Integrates C (g (f b)) (g (f a)))
    (x : Inside (g (f b)) (g (f a)) X) (y : Inside (g (f b)) (g (f a)) Y) :
    Agree (intrinsic A (DInv F (UInv G x)) (DInv F (UInv G y))) (intrinsic C x y) :=
  down_up F G ab P Q sa
    (ReverseCellSupport.repair_exact (CofinalChartIntegral.geometry G)
      (F.strict_order a b (refl _) ab (refl _)) Q R T).1.1 T x y

theorem up_down_repair (F : Up f a b) (G : Down g (f a) (f b)) (ab : lt a b)
    (P : Budget f A B a b)
    (Q : Budget (fun t=>neg (g t)) B (Reflect C) (f a) (f b))
    (R : ReverseCellSupport.Repair (fun t=>neg (g t)) B (Reflect C) (f a) (f b))
    (sa : Supply (ordinary A a b)) (T : Integrates C (g (f b)) (g (f a)))
    (x : Inside (g (f b)) (g (f a)) X) (y : Inside (g (f b)) (g (f a)) Y) :
    Agree (intrinsic A (UInv F (DInv G x)) (UInv F (DInv G y))) (intrinsic C x y) :=
  up_down F G ab P Q sa
    (reflected_repair_supply G (F.strict_order a b (refl _) ab (refl _)) Q R T) T x y

#print axioms down_down
#print axioms down_up
#print axioms up_down
#print axioms reflected_repair_supply
#print axioms down_down_repair
#print axioms down_up_repair
#print axioms up_down_repair
end MixedDirectedIntegrals
