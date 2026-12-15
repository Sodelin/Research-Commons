import ExecutableLeafScan1940
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace CoefficientPole.QuarterSplitBoundary
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis compute)
open RationalProgram (eval)
open ExecutableLeafScan (leaf Hit)

/-- Square of 16x²−16x+3; two repeated zeros lie between 0 and 1. -/
def q : Row := ⟨[9,-96,352,-512,256],1,by decide⟩
def basis : Basis q.num := (compute q.num).get (by decide)
def supportExpr := MasonGridRoot.supportForm basis
def quarter : Value := ⟨1,2,by decide⟩
theorem same_at_three :
    0 < (eval supportExpr (atom 0)).v ∧
    0 < (eval supportExpr (atom 1)).v ∧
    0 < (eval supportExpr (atom 2)).v := by decide
theorem first_split_misses :
    leaf supportExpr (atom 0) (atom 1)=none ∧
    leaf supportExpr (atom 1) (atom 2)=none := ⟨rfl,rfl⟩
theorem second_split_detects :
    leaf supportExpr (atom 0) quarter=some (.cross (atom 0) quarter) ∧
    leaf supportExpr quarter (atom 1)=some (.cross quarter (atom 1)) := ⟨rfl,rfl⟩
def firstRoot : Value := ⟨1,4,by decide⟩
theorem original_zero : (MasonGuardRational.read q firstRoot).v=0 := rfl
#print axioms same_at_three
#print axioms first_split_misses
#print axioms second_split_detects
#print axioms original_zero
end CoefficientPole.QuarterSplitBoundary
