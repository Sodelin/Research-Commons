import RelationalPullComposition1715
set_option autoImplicit false
namespace PullCompositionCoupling
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same)
open ExpandingChartTagSupport (RelPull)
open RelationalPullComposition (Weight)

def input : RationalDensity.Graph := fun _ u=>u=atom 1
def firstWeight (_ _ v : Value) := v=atom 1
def secondWeight (_ v w : Value) := v=atom 2 ∧ w=atom 3

/-- Separate existentials for the two stages can both hold while no actual
    intermediate ordinate is compatible. -/
theorem independent_reads :
    (∃ v,firstWeight (atom 0) (atom 1) v) ∧
      (∃ v,secondWeight (atom 0) v (atom 3)) :=
  ⟨⟨atom 1,rfl⟩,⟨atom 2,⟨rfl,rfl⟩⟩⟩

theorem no_joint_read :
    ¬RelPull (fun v=>v) (Weight (fun v=>v) secondWeight firstWeight) input (atom 0) (atom 3) := by
  rintro ⟨z,u,h,e,y,v,tr,v1,v2,_⟩
  have bad : (atom 1).v = (atom 2).v := congrArg Value.v (v1.symm.trans v2)
  exact (by decide : (1:Int)≠2) bad

#print axioms independent_reads
#print axioms no_joint_read
end PullCompositionCoupling
