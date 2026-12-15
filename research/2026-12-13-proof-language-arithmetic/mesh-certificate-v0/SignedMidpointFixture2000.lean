import ExecutableLeafScan1940
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace CoefficientPole.SignedMidpointFixture
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis compute)
open RationalProgram (eval)
open ExecutableLeafScan (leaf Hit)

/-- (8x²−16x+7)² is a positive scalar multiple of ((x−1)²−1/8)². -/
def q : Row := ⟨[49,-224,368,-256,64],1,by decide⟩
def basis : Basis q.num := (compute q.num).get (by decide)
def supportExpr := MasonGridRoot.supportForm basis
theorem signed :
    0 < (eval supportExpr (atom 0)).v ∧
    (eval supportExpr (atom 1)).v < 0 ∧
    0 < (eval supportExpr (atom 2)).v := by decide
theorem endpoints_hide : leaf supportExpr (atom 0) (atom 2) = none := rfl
theorem midpoint_reveals :
    leaf supportExpr (atom 0) (atom 1) = some (.cross (atom 0) (atom 1)) := rfl
theorem two_sign_changes :
    leaf supportExpr (atom 1) (atom 2) = some (.cross (atom 1) (atom 2)) := rfl
#print axioms signed
#print axioms endpoints_hide
#print axioms midpoint_reveals
#print axioms two_sign_changes
end CoefficientPole.SignedMidpointFixture
