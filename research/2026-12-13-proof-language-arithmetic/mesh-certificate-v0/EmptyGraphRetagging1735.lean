import BidirectionalReadout1735
import DenseConstantIntegral1600
set_option autoImplicit false
namespace EmptyGraphRetagging
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same)
open MovingWindow (atom)
open SignedOrderCore
open CutAudit (lt)
open OrdinaryTag (Sum ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Late Supply)
open NamedGraph (Agree)
open SquareTagIntegration (ApproxMatch)

def absent : Graph := fun _ _=>False
def constant : Graph := fun _ v=>Same v (atom 1)
def idChart (x : Value) := x

theorem geometry (a b : Value) : CofinalMeshBudget.Geometry idChart a b :=
  ⟨⟨fun _ _ _ H _=>H,fun _ _ _ H _=>H⟩,fun j hj=>⟨j,hj,fun _ _ _ _ _ H=>H⟩⟩

theorem forward (a b : Value) : FlexibleMeshBudget.Cofinal idChart absent constant a b := by
  intro m hm
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ H=>False.elim H⟩

theorem no_sum {k : Int} {a b v : Value} (p : Sum absent k a b v) : False := by
  induction p with
  | leaf _ _ _ _ H => exact H
  | join _ _ L _ => exact L

theorem no_supply (a b : Value) : ¬Supply (ordinary absent a b) := by
  intro S
  obtain ⟨_,_,_,P⟩ := S 0
  exact no_sum P

theorem target_ready {a b : Value} (ab : lt a b) : Integrates constant a b := by
  apply DenseConstantIntegral.integrates ab _ (fun _ _ H=>H)
  intro t _ _ at' tb H K
  exact ⟨t,atom 1,at',tb,H,K,rfl⟩

theorem exact_boundary {a b : Value} (ab : lt a b) :
    Integrates constant a b ∧ FlexibleMeshBudget.Cofinal idChart absent constant a b ∧
      Agree (ordinary absent a b) (ordinary constant a b) ∧
      ¬ ApproxMatch (ordinary constant a b) (ordinary absent a b) ∧
      ¬ Integrates absent a b := by
  have T := target_ready ab
  have P := FlexibleMeshBudget.matching (geometry a b) (forward a b) ab
  exact ⟨T,forward a b,
     SquareTagIntegration.agree_match (MixedCriterion.law T.2) P,
     fun Q=>no_supply a b ((BidirectionalReadout.reverse_iff_supply P T).mp Q),
     fun H=>no_supply a b H.1⟩

#print axioms geometry
#print axioms forward
#print axioms no_supply
#print axioms target_ready
#print axioms exact_boundary
end EmptyGraphRetagging
