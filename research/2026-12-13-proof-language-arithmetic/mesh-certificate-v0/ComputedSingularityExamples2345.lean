import ComputedSingularityCatalog2345
import LocalHoleNotGlobal2335
set_option autoImplicit false
set_option maxRecDepth 10000
namespace CoefficientPole.ComputedSingularityExamples2345
open ComputedSingularityCatalog2345 (total inventory)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open LocalHoleNotGlobal2335 (p q)
private def zeroRow : Row := ⟨[],1,by decide⟩

theorem undefined : inventory (total p zeroRow (atom 0) (atom 3) (by decide)) = none := by decide
#eval inventory (total p q (atom 0) (atom 3) (by decide))
#eval inventory (total p q (atom 1) (atom 1) (by decide))
#eval inventory (total p q (atom 2) (atom 2) (by decide))
#eval inventory (total p q (atom 1) (atom 2) (by decide))
#print axioms undefined
end CoefficientPole.ComputedSingularityExamples2345
