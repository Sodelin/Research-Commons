import MasonActualFactorTransport1500
import MasonQuotientRestock1500
import MasonBasisRowsEqual1500
set_option autoImplicit false
namespace CoefficientPole.MasonWholeBasisInvariant
open MasonActualLayers (fromTrace)
open MasonActualFactorTransport (actual observed)
open MasonStripRowsTransport (QuotientTransport)
open MasonRawMultiplicityBasis (basis)
open MasonStripScale (Rel)
open MasonBasisRestock (Rows)
open StockDerivativeStrip (Trace run)
open MasonStripRunScale (source_scan)

def quotientTransport : QuotientTransport :=
  fun degree dividend divisor A B => StockQuotientRestock.relate divisor dividend A B degree

private theorem factorRows_eq {p : List Int} {rs : List (List Int)} (W : MasonActualLayers.Witness p rs) :
    MasonRawMultiplicityBasis.factorRows W=observed W := by
  cases W <;> rfl

theorem observed_eq {p z : List Int} {n h : Nat} (T : Trace p n z h) :
    (basis T).rows = observed (fromTrace T) :=
  (MasonRawMultiplicityBasis.basis_rows T).trans (factorRows_eq (fromTrace T))

def raw_aligned {p z q w : List Int} {n h m v : Nat}
    (T : Trace p n z h) (U : Trace q m w v) (R : Rel p q) :
    Rows (basis T).rows (basis U).rows :=
  (observed_eq T).symm ▸ (observed_eq U).symm ▸ actual quotientTransport T U R

/-- The complete normalized multiplicity-indexed row list is invariant
    under independent live scalar recoding of the raw input. -/
theorem normalized {p q : List Int} (R : Rel p q) :
    (MasonNormalizedBasis.compute p).map (fun B=>B.rows) =
      (MasonNormalizedBasis.compute q).map (fun B=>B.rows) := by
  unfold MasonNormalizedBasis.compute MasonRawMultiplicityBasis.compute run
  split
  · rename_i h
    split
    · rfl
    · rename_i j e
      cases (source_scan R).symm.trans h |>.symm.trans e
  · rename_i i h
    split
    · rename_i e
      cases (source_scan R).symm.trans h |>.symm.trans e
    · exact congrArg some (MasonBasisRowsEqual.finalized_rows_equal _ _ (raw_aligned _ _ R))

#print axioms quotientTransport
#print axioms observed_eq
#print axioms raw_aligned
#print axioms normalized
end CoefficientPole.MasonWholeBasisInvariant
