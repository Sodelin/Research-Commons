import MasonRosterPeel1405
import MasonStripRunScale1405
set_option autoImplicit false
namespace CoefficientPole.MasonStripFactorRead
open MasonStripScale (Rel gcd_read deriv)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)
open StockDerivativeStrip (next)
open StockSquarefree (Squarefree)
open IntegerRowArithmetic (scale_coeff)
open StockPowerInventory (Roster)

theorem squarefree_agrees {p q : List Int} (r : Rel p q) (live : Live p) :
    Squarefree p ↔ Squarefree q := by
  unfold Squarefree
  rw [gcd_read r (deriv r) live]

/-- One actual step of scaled raw input has the same degree readout as
a peel of the certified model, including when a constant is reached. -/
theorem peeled_read {p q g rad d : List Int} (T : Roster q g rad d)
    (R : Rel p q) (hp : Live p) :
    ListDegree.lastDegree (next p) = ListDegree.lastDegree (StockRosterPeel.peel T).p' := by
  have eq := gcd_read R (deriv R) hp
  obtain ⟨s,t,a,b,H⟩ := StockRosterPeel.actual_peel T
  have U : Rel (next q) (StockRosterPeel.peel T).p' :=
    ⟨s,t,a,b,fun k=>(scale_coeff _ _ _).symm.trans ((H k).trans (scale_coeff _ _ _))⟩
  exact eq.trans (MasonStripRunScale.source_scan U)

#print axioms squarefree_agrees
#print axioms peeled_read
end CoefficientPole.MasonStripFactorRead
