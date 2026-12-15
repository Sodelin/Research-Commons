import MasonSuffixSlots1525
import MasonSparseExtension1525
set_option autoImplicit false
namespace CoefficientPole.MasonCompactUnique
open MasonIndependentRoster (Row)
open MasonSuffixSlots (densePrefix)
open MasonTerminalSlots (terminal_units)
open StockSparseBasis (compact)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open MasonRawMultiplicityBasis (Basis)

private theorem drop_shift (h : Nat) (r : Row) (rs : List Row) :
    (r::rs).drop (h+1)=rs.drop h := rfl

private theorem empty_drop (h : Nat) : ([] : List Row).drop h=[] := by
  cases h <;> rfl

theorem all_unit_compact (n : Nat) (rows : List Row) (U : ∀ r,r∈rows → r=[1]) :
    compact n rows=[] := by
  induction rows generalizing n with
  | nil => rfl
  | cons f fs ih =>
    have e := U f (.head _)
    have behind := ih (n+1) (fun r h=>U r (.tail _ h))
    rw [e,compact]
    exact behind

/-- Truncating at a depth past every non-unit slot, and filling any
    missing slots with the canonical unit, preserves the actual sparse row list. -/
theorem compact_prefix (h n : Nat) (rows : List Row)
    (U : ∀ r,r∈rows.drop h → r=[1]) :
    compact n (densePrefix h rows)=compact n rows := by
  induction h generalizing n rows with
  | zero =>
    exact (all_unit_compact n rows U).symm
  | succ h ih =>
    cases rows with
    | nil =>
      have z : ∀ r,r∈([] : List Row).drop h → r=[1] := by
        intro r e
        rw [empty_drop] at e
        cases e
      change compact n ([1]::densePrefix h [])=[]
      rw [compact]
      exact ih (n+1) [] z
    | cons f fs =>
      have e := ih (n+1) fs (fun r E=>U r ((drop_shift h f fs).symm ▸ E))
      change compact n (f::densePrefix h fs)=compact n (f::fs)
      rw [compact,compact,e]

/-- Independently supplied bases may have different declared lengths and
    any number of terminal unit entries, but their actual sparse reports
    are literally identical, with each retained exponent preserved. -/
theorem sparse_unique {p z : Row} {d h : Nat} (T : StockDerivativeStrip.Trace p d z h)
    (A B : Basis p) (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    compact 1 A.rows=compact 1 B.rows :=
  (compact_prefix h 1 A.rows (terminal_units T A SA)).symm.trans
    ((congrArg (compact 1) (MasonSuffixSlots.actual_dense_prefix T A B SA SB)).trans
      (compact_prefix h 1 B.rows (terminal_units T B SB)))

theorem same_compact_all_indices {p z : Row} {d h : Nat} (T : StockDerivativeStrip.Trace p d z h)
    (A B : Basis p) (SA : Each Compact A.rows) (SB : Each Compact B.rows) (n : Nat) :
    compact n A.rows=compact n B.rows :=
  (compact_prefix h n A.rows (terminal_units T A SA)).symm.trans
    ((congrArg (compact n) (MasonSuffixSlots.actual_dense_prefix T A B SA SB)).trans
      (compact_prefix h n B.rows (terminal_units T B SB)))

theorem common_padding {p z : Row} {d h : Nat} (T : StockDerivativeStrip.Trace p d z h)
    (A B : Basis p) (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
     ∃ a b : Nat,A.rows++StockSparsePadding.unitTail a=B.rows++StockSparsePadding.unitTail b :=
  (StockSparsePadding.equals_iff_padded SA SB 1).mp (sparse_unique T A B SA SB)

#print axioms all_unit_compact
#print axioms compact_prefix
#print axioms sparse_unique
#print axioms same_compact_all_indices
#print axioms common_padding
end CoefficientPole.MasonCompactUnique
