import WeightedGauge
import LedgerAudit
set_option autoImplicit false
namespace WeightedGauge
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedGraph (Agree)
open WindowSlope (le)
open GaugeWindow (increment)
variable {a b : Value} {P : Value → Family}
variable {D : (Value → Prop) → (Value → Prop) → Family → Prop}

/-- The verification layer only needs supplied primitive readings and
    arbitrarily narrow certified ledgers. A derivative and compactness
    may produce those receipts, but are not repeated at verification. -/
theorem verify (s : EndpointTest.Supplied P a b) (r : Supply (GaugeLedger.readings P D a b)) :
    le a b ∧ Supply (increment P a b) ∧ Cauchy (increment P a b) ∧
    Supply (sums P D a b) ∧ Cauchy (sums P D a b) ∧
      Agree (sums P D a b) (increment P a b) ∧ ∀ p,
        (Lower (sums P D a b) p ↔ Lower (increment P a b) p) ∧
        (Upper (sums P D a b) p ↔ Upper (increment P a b) p) := by
  obtain ⟨ab,h,c,_,e,_⟩ := LedgerAudit.verify s r
  exact ⟨ab,h,c,converge r h e⟩

#print axioms verify
end WeightedGauge
