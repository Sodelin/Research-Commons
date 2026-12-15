import CancelledHoleAudit2325
import RationalReduction2325
set_option autoImplicit false
set_option maxRecDepth 10000
namespace CoefficientPole.ComputedHoleFixture2325
open CancelledHoleAudit2325 (oldNum oldDen one reducedNum quotientValue)
open RationalReduction2325 (reduce residualNum residualDen)
open MasonGuardRational (read)
open MovingWindow (atom)
open AdjacentSplice (Same)
def hole := reduce oldNum oldDen ⟨1,by decide⟩
def pole := reduce one oldDen ⟨1,by decide⟩
def x := atom 1

theorem hole_at_one :
    (read hole.common x).v=0 ∧ (read (residualDen hole) x).v≠0 ∧
    Same (quotientValue (residualNum hole) (residualDen hole) x) (atom 2) := by
  refine ⟨by decide,by decide,?_⟩
  unfold Same
  decide

theorem pole_at_one :
    (read pole.common x).v≠0 ∧ (read (residualDen pole) x).v=0 ∧
    (read (residualNum pole) x).v≠0 := by decide

#print axioms hole_at_one
#print axioms pole_at_one
end CoefficientPole.ComputedHoleFixture2325
