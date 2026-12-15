import MonotoneMeshBudget
set_option autoImplicit false
namespace CubeRankSharp
open ModulusZone (Value)
open MovingWindow (atom)
open CubicTiltFTC (cube)
open RelationalTail (Sep)
open WindowSlope (le)
open CutAudit (lt)
open MonotoneMeshBudget (Geometry)
open SignedOrderCore

def x : Value := ⟨45,23,by decide⟩
def y : Value := atom 2

theorem tooSmall : le (atom 1) x ∧ lt x y ∧ le y (atom 2) ∧
    Sep 2 (cube x) (cube y) ∧ ¬ Sep 22 x y := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (23:Int)≤45; decide
  · change (45:Int)<46; decide
  · change (2:Int)≤2; decide
  · change (12167:Int)≤12422; decide
  · change ¬ (23:Int)≤22; decide

/-- For integral rank multipliers on the whole closed window, 12 is optimal. -/
theorem rank_minimum (D : Int) (g : Geometry cube (atom 1) (atom 2) D) : 12≤D := by
  have h := g.2.2.2 2 x y (by decide) tooSmall.1 tooSmall.2.1
    tooSmall.2.2.1 tooSmall.2.2.2.1
  change (23:Int)≤ D*2*1 at h
  rw [PairArithmetic.timesComm (D*2) 1, Int.one_mul] at h
  apply order
  intro c
  have d := (gap D 12).mp c
  change Int.NonNeg ((12-D)-1) at d
  rw [Int.sub_eq_add_neg (a := 12-D), Int.sub_eq_add_neg (a := 12) (b := D), PairArithmetic.comm 12 (-D),
    PairArithmetic.asc, PairArithmetic.comm (-D)] at d
  have e : D≤11 := d
  exact (by decide : ¬ (23:Int)≤22) (tri h (rightScale (positive 1) e))

theorem rank_optimum (D : Int) :
    Geometry cube (atom 1) (atom 2) D ↔ 12≤D := by
  refine ⟨rank_minimum D,?_⟩
  intro cap
  have z : LocalSquareSubstitution.Enclosed (atom 1) (atom 2) := by
    refine ⟨?_, ?_, ?_⟩
    · change (1:Int)≤1; decide
    · change (1:Int)<2; decide
    · change (2:Int)≤2; decide
  have G := MonotoneMeshBudget.cube z
  refine ⟨tri (positive 11) cap,G.2.1,G.2.2.1,?_⟩
  intro j p q hj ap pq qb im
  have a := G.2.2.2 j p q hj ap pq qb im
  have d := (gap _ _).mp pq
  exact tri a (rightScale d (rightScale hj cap))

#print axioms tooSmall
#print axioms rank_minimum
#print axioms rank_optimum
end CubeRankSharp
