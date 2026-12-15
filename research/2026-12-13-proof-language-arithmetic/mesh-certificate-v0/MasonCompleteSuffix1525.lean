import MasonTerminalSlots1525
import MasonStripRunScale1405
set_option autoImplicit false
namespace CoefficientPole.MasonCompleteSuffix
open MasonIndependentRoster (Row radical)
open MasonSuffixProfile (suffixes actual_suffixes)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open MasonRawMultiplicityBasis (Basis)
open StockRosterRemoved (Outputs)
open MasonStripScale (Rel flip)
open MasonStripRunScale (trans)

theorem unit_radical (rows : List Row) (H : ∀ r,r∈rows → r=[1]) : radical rows=[1] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change IntegerRowArithmetic.product r (radical rs) = [1]
    rw [H r (.head _),ih (fun p e=>H p (.tail _ e))]
    rfl

private theorem drop_shift (n : Nat) (rs : List Row) : rs.drop (n+1)=rs.tail.drop n := by
  cases rs with
  | nil => cases n <;> rfl
  | cons r rs => rfl

theorem suffix_append (n : Nat) (rs : List Row) :
    suffixes (n+1) rs = suffixes n rs ++ [radical (rs.drop n)] := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    change radical rs :: suffixes (n+1) rs.tail =
      radical rs :: (suffixes n rs.tail ++ [radical (rs.drop (n+1))])
    rw [ih rs.tail,drop_shift]

def merge {x y z : List Row} (A : Outputs x y) (B : Outputs x z) : Outputs y z :=
  match A, B with
  | .nil, .nil => .nil
  | .cons P U, .cons Q V => .cons (trans (flip P) Q) (merge U V)

def last_unit {y z : List Row} (A : Outputs y z) : Outputs (y++[[1]]) (z++[[1]]) :=
  match A with
  | .nil => .cons (StockRosterTrace.reflexive [1]) .nil
  | .cons P T => .cons P (last_unit T)

def complete_compare {p z : Row} {n h : Nat} (T : StockDerivativeStrip.Trace p n z h)
    (A B : Basis p) (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    Outputs (suffixes (h+1) A.rows) (suffixes (h+1) B.rows) := by
  rw [suffix_append,suffix_append,
    unit_radical _ (MasonTerminalSlots.terminal_units T A SA),
    unit_radical _ (MasonTerminalSlots.terminal_units T B SB)]
  exact last_unit (merge (actual_suffixes T A) (actual_suffixes T B))

#print axioms unit_radical
#print axioms suffix_append
#print axioms complete_compare
end CoefficientPole.MasonCompleteSuffix
