import ExecutableRawDecision1945
set_option autoImplicit false
namespace CoefficientPole.ExecutableRawSmoke
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open ExecutableRawDecision
open ModulusZone (Value)
open WindowSlope (le)

def zero : Row := ⟨[0,0],1,by decide⟩
def one : Row := ⟨[1],1,by decide⟩
def linear : Row := ⟨[-1,1],1,by decide⟩

def describe (p : Row) (a b : Value) (o : le a b) : String :=
  match (run p a b o).val with
  | .guard n s =>
    if RationalProgram.verify a b s (.recip n (QuotientPacket.expression (MasonGuardPacket.coefficients p)))
    then "returned tree accepted by verifier" else "invalid tree"
  | .zero x => "exact zero at numerator " ++ toString x.v
  | .bracket x y => "support bracket " ++ toString x.v ++ ", " ++ toString y.v

#eval describe zero (atom 0) (atom 1) (by decide)
#eval describe one (atom 1) (atom 1) (by decide)
#eval describe linear (atom 1) (atom 2) (by decide)
end CoefficientPole.ExecutableRawSmoke
