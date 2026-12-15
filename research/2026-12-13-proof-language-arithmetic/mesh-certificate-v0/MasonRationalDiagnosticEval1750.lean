import MasonRationalDiagnostic1750
set_option autoImplicit false
namespace CoefficientPole.MasonRationalDiagnosticEval
open MasonGeneralRationalABC (Row Triple)
open ListDegree (coefficients)

private def row (num : List Int) : Row := ⟨num,1,by decide⟩
private def trial (a b c : List Int) : String :=
  let T : Triple := ⟨row a,row b,row c⟩
  match MasonRationalDiagnostic.decide T with
  | .inr _ => "accept"
  | .inl (.sum m) => "sum@"++toString m.index
  | .inl (.zeroA _) => "zero-a"
  | .inl (.zeroB _) => "zero-b"
  | .inl (.zeroC _) => "zero-c"
  | .inl (.constants _ _) => "constants"
  | .inl (.shared S) => "shared:"++toString S.row++"; q="++toString S.left.q++","++toString S.right.q

#eval trial [2,1] [1,-1] [3,1]
#eval trial [0,0,0] [0,1] [0,1,0]
#eval trial [0,1] [] [0,1]
#eval trial [0,1] [0,-1] [0,0,0]
#eval trial [2] [3] [5]
#eval trial [0,2] [0,3] [0,5]
#eval trial [0,2] [2,2] [2,4,0,0]
end CoefficientPole.MasonRationalDiagnosticEval
