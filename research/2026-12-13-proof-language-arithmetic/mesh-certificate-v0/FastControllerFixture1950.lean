import FastController1950
import GridPreflight1950
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace CoefficientPole.FastControllerFixture
open MovingWindow (atom)
open GridPreflight (positiveB linearB)
open TypedGridController (Result)

def pos : Result := (FastController.run positiveB (atom 0) (atom 2) (by decide)).val
def neg : Result := (FastController.run linearB (atom 0) (atom 2) (by decide)).val

theorem positive_bypass : pos = .guard := rfl
theorem signed_bypass : neg = .bracket (atom 0) (atom 2) := rfl

def kind : Result → String
  | .guard => "guard"
  | .zero _ => "rational zero"
  | .bracket _ _ => "bracket"

#eval kind pos
#eval kind neg
#print axioms positive_bypass
#print axioms signed_bypass
end CoefficientPole.FastControllerFixture
