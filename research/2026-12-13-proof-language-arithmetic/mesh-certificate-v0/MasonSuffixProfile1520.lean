import MasonRosterSlot1520
set_option autoImplicit false
namespace CoefficientPole.MasonSuffixProfile
open MasonIndependentRoster (Row radical packet)
open MasonRosterSlot (specs tick label specs_peel compiler_specs radical_specs drop_label)
open StockPowerInventory (Roster)
open StockRosterPeel (peel)
open StockRosterRemoved (Outputs peeledRadicals)
open MasonRawMultiplicityBasis (Basis)

def suffixes (n : Nat) (rows : List Row) : List Row :=
  match n with
  | 0 => []
  | k+1 => radical rows::suffixes k rows.tail

private theorem forget_labels (n : Nat) (rows : List Row) :
    (label n rows).map Prod.fst=rows := by
  induction rows generalizing n with
  | nil => rfl
  | cons f fs ih => exact congrArg (f::·) (ih (n+1))

theorem all_peels (n : Nat) {p g r h : Row} {rows : List Row}
    (T : Roster p g r h) (S : specs T = label 0 rows) :
    peeledRadicals n T = suffixes n rows := by
  induction n generalizing p g r h rows with
  | zero => rfl
  | succ n ih =>
    have root := (radical_specs T).trans (congrArg (fun xs=>radical (xs.map Prod.fst)) S)
    rw [forget_labels] at root
    have next := (specs_peel T).trans ((congrArg tick S).trans (drop_label rows))
    change r :: peeledRadicals n (peel T).roster = radical rows :: suffixes n rows.tail
    exact (congrArg (fun head=>head::peeledRadicals n (peel T).roster) root).trans
      (congrArg (radical rows::·) (ih (peel T).roster next))

/-- The measured quotients of any actual raw trace correspond to the
    concrete suffix products of any independently certified basis. -/
def actual_suffixes {p z : Row} {n len : Nat} (T : StockDerivativeStrip.Trace p n z len)
    (B : Basis p) : Outputs (StockDerivativeStrip.removedRows T) (suffixes len B.rows) := by
  have e := all_peels len (packet B) (compiler_specs 0 B.squarefree B.pairwise)
  exact e ▸ (MasonIndependentRoster.actual_radicals T B)

theorem concrete_gaps :
    suffixes 4 [[1],[1,1],[-1,1]] =
      [radical [[1],[1,1],[-1,1]], radical [[1,1],[-1,1]],radical [[-1,1]],[1]] := rfl

#print axioms all_peels
#print axioms actual_suffixes
#print axioms concrete_gaps
end CoefficientPole.MasonSuffixProfile
