import MasonStockQuotientDegree
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.MasonGcdConstantAudit
open StockQuotientDegree (derivativeDegrees readings)
open IntegerPseudoEuclid (combine)
open ListDegree (lastDegree)
open IntegerRowArithmetic (plus)
open MasonCertificateCheck (sameRows)

theorem one_constant_fixture :
    sameRows [0,1] (plus [-1,1] [1]) = true ∧
    lastDegree (combine [-1,1] [1]).row = some 0 ∧
    readings (derivativeDegrees [-1,1] ⟨1,by decide⟩) = (1,0,1) ∧
    readings (derivativeDegrees [1] ⟨0,by decide⟩) = (0,0,0) ∧
    readings (derivativeDegrees [0,1] ⟨1,by decide⟩) = (1,0,1) ∧
    (1 : Nat) < 1+0+1 := by decide

theorem all_constants_obstruction :
    sameRows [3] (plus [1] [2]) = true ∧
    lastDegree (combine [1] [2]).row = some 0 ∧
    readings (derivativeDegrees [1] ⟨0,by decide⟩) = (0,0,0) ∧
    readings (derivativeDegrees [2] ⟨0,by decide⟩) = (0,0,0) ∧
    readings (derivativeDegrees [3] ⟨0,by decide⟩) = (0,0,0) ∧
    ¬ (0 : Nat) < 0+0+0 := by decide

#print axioms one_constant_fixture
#print axioms all_constants_obstruction
end CoefficientPole.MasonGcdConstantAudit
