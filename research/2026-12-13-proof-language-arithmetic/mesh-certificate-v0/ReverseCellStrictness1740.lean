import ReverseCellSupport1740
import EmptyGraphRetagging1735
set_option autoImplicit false
namespace ReverseCellStrictness
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutAudit (lt)
open WindowSlope (area)
open MovingWindow (atom)
open RelationalTail (Supply Sep)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open AdjacentSplice (Same)
open NamedGraph (Agree constant)
open EmptyGraphRetagging (idChart)
open SignedOrderCore

def flat (v : Value) : Graph := fun _ u=>Same u v
abbrev a := atom 0
abbrev b := atom 1
private theorem ab : lt a b := by change (0:Int)<1; decide

theorem repairs : ReverseCellSupport.Repair idChart (flat a) (flat b) a b := by
  intro x y z _ _ _ _ X Y _
  exact ⟨z,a,X,Y,rfl⟩

theorem flat_dense (v : Value) : Dense (flat v) a b := by
  intro t p q H I J K
  exact ⟨t,v,H,I,J,K,rfl⟩

theorem reads_not_agree : ¬Agree (ordinary (flat a) a b) (ordinary (flat b) a b) := by
  intro A
  let z := area a b a
  let o := area a b b
  have B : Agree (ordinary (flat a) a b) (constant z) :=
    DenseConstantIntegral.agreement (fun _ _ H=>H)
  have C : Agree (ordinary (flat b) a b) (constant o) :=
    DenseConstantIntegral.agreement (fun _ _ H=>H)
  have s : ∀ v, Supply (ordinary (flat v) a b) :=
    fun v=>OrdinaryTag.supply.mpr ⟨ab,flat_dense v⟩
  have E := NamedGraph.trans (s b) (NamedGraph.trans (s a) ⟨B.2,B.1⟩ A) C
  obtain ⟨n,T⟩ := E.2 1 (positive 0)
  exact T o z ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩ (by change (1:Int)≤1; decide : Sep 1 z o)

theorem strict :
    ReverseCellSupport.Repair idChart (flat a) (flat b) a b ∧
    Integrates (flat a) a b ∧ Integrates (flat b) a b ∧
    ¬ FlexibleMeshBudget.Cofinal idChart (flat a) (flat b) a b := by
  have A := DenseConstantIntegral.integrates ab (flat_dense a) (fun _ _ H=>H)
  have B := DenseConstantIntegral.integrates ab (flat_dense b) (fun _ _ H=>H)
  exact ⟨repairs,A,B,fun P=>reads_not_agree
    (ReverseCellSupport.repair_exact (EmptyGraphRetagging.geometry a b) ab P repairs B).2⟩

#print axioms strict
#print axioms reads_not_agree
end ReverseCellStrictness
