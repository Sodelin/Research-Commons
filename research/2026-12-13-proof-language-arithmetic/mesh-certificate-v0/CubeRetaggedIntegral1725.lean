import FlexibleChartIntegral1725
import FlexibleTagStrictness1725
import RationalPowerTagObstruction1645
set_option autoImplicit false
namespace CubeRetaggedIntegral
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Sat Same same_trans)
open SignedOrderCore PairArithmetic
open Spike.Stack (transV)
open MovingWindow (atom)
open RelationalTail (Sep mid Supply)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open CubicTiltFTC (cube)

def Full : Graph := fun _ v=>Same v (atom 1)
def Sparse : Graph := DenseRationalSquareObstruction.graph (atom 1)
def Weighted : Graph := CubeTagIntegration.pull Full

private theorem u18 : lt (atom 1) (atom 8) := by change (1:Int)<8; decide
private theorem u12 : lt (atom 1) (atom 2) := by change (1:Int)<2; decide
private theorem box : LocalSquareSubstitution.Enclosed (atom 1) (atom 2) :=
  ⟨refl _,u12,refl _⟩

private theorem full_integrates : Integrates Full (atom 1) (atom 8) := by
  apply DenseConstantIntegral.integrates u18 _ (fun _ _ h=>h)
  intro t p q A B L R
  exact ⟨t,atom 1,A,B,L,R,rfl⟩

private theorem density_sparse : Dense Sparse (atom 1) (atom 8) :=
  RationalPowerTagObstruction.positive_dense _ _ _ (refl _) u18

private theorem dense_cell {G : Graph} (D : Dense G (atom 1) (atom 8))
    {x y : Value} (A : le (atom 1) x) (P : lt x y) (B : le y (atom 8)) :
    ∃ z v,le x z ∧ le z y ∧ G z v := by
  have w : Sep (x.d*y.d) x y := by
    have h := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp P)
    rw [timesComm _ 1,Int.one_mul] at h
    exact h
  have h := RelationalTail.halve w
  have j := mulPos (positive 1) (mulPos x.pos y.pos)
  have xu := RelationalTail.pos j h.1
  have uy := RelationalTail.pos j h.2
  obtain ⟨z,v,_,_,xz,zy,q⟩ := D (mid x y) x y (transV A (weak xu)) (transV (weak uy) B) xu uy
  exact ⟨z,v,weak xz,weak zy,q⟩

theorem weighted_supply : Supply (ordinary Weighted (atom 1) (atom 2)) := by
  apply OrdinaryTag.supply.mpr
  refine ⟨u12,CubeTagIntegration.density.mpr ?_⟩
  intro t p q A B L R
  exact ⟨t,A,B,L,R,cube t,atom 1,rfl,rfl⟩

/-- Independently specified source values 3t² integrate exactly against
    the sparse target, even though its direct cube pullback has no mesh. -/
theorem exact_and_no_direct :
    Integrates Weighted (atom 1) (atom 2) ∧
    Agree (ordinary Weighted (atom 1) (atom 2)) (ordinary Sparse (atom 1) (atom 8)) ∧
    ¬Supply (ordinary (CubeTagIntegration.pull Sparse) (atom 1) (atom 2)) := by
  have geo := CofinalMeshBudget.fixed (MonotoneMeshBudget.cube box)
  obtain ⟨B,b,h⟩ := IntegralOrdinateBound.bounded full_integrates
  have C := FlexibleMeshBudget.image_tag geo (CubeTagIntegration.cofinal box b h)
  have F : FlexibleMeshBudget.Cofinal cube Weighted Sparse (atom 1) (atom 2) := by
    apply FlexibleMeshBudget.replace_target C
    intro x y z u ax xy yb _ _ U
    have L := CubeWindowGeometry.positive_weak (refl _) ax
    have R := CubeWindowGeometry.positive_weak (transV ax (weak xy)) yb
    have M := CubeWindowGeometry.positive_order ax xy
    obtain ⟨z',v,l,r,P⟩ := dense_cell density_sparse L M R
    obtain ⟨q,w,hit,_,uW⟩ := U
    exact ⟨z',l,r,z',v,P,rfl,same_trans P.2 (same_trans hit.symm uW)⟩
  have O := RationalPowerTagObstruction.dense_cube_failure
  have A := FlexibleMeshBudget.recover geo F u12 weighted_supply O.1
  exact ⟨A.1,A.2,O.2⟩

#print axioms weighted_supply
#print axioms exact_and_no_direct
end CubeRetaggedIntegral
