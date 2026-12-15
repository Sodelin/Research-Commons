import MasonBasisRestock1445
set_option autoImplicit false
namespace CoefficientPole.MasonStripRowsTransport
open StockDerivativeStrip (Trace removedRows next run)
open ListDegree (coefficients lastDegree last_exact)
open IntegerDegree (Degree)
open MasonStripScale (Rel next_rel traceDegree same_degree)
open StockPolynomialPacking (Divides)
open MasonBasisRestock (Rows)
open MasonStripRunScale (source_scan)

abbrev QuotientTransport : Type :=
  ∀ {a b d e : List Int} {n : Nat},
    Degree (coefficients d) n → Rel a b → Rel d e →
    (L : Divides d a) → (R : Divides e b) → Rel L.q R.q

/-- Synchronizes the actual quotient rows of independently constructed
    raw traces, not only their lengths or degree readouts. -/
def rows_of_traces (Q : QuotientTransport) {p z q w : List Int} {n h m v : Nat}
    (T : Trace p n z h) (U : Trace q m w v) (r : Rel p q) :
    Rows (removedRows T) (removedRows U) :=
  match T,U with
  | .stop _,.stop _ => .nil
  | .stop A,.hop B _ _ _ => False.elim (Nat.noConfusion (same_degree r A B))
  | .hop A _ _ _,.stop B => False.elim (Nat.noConfusion (same_degree r A B))
  | .hop A C _ T,.hop _ E _ U =>
    let d := next_rel r (traceDegree T) ⟨_,A.2⟩
    .cons (Q (traceDegree T) r d C.original E.original) (rows_of_traces Q T U d)
termination_by structural T

inductive SameResultRows : Option (List (List Int)) → Option (List (List Int)) → Type where
  | none : SameResultRows none none
  | some {r s : List (List Int)} (R : Rows r s) : SameResultRows (some r) (some s)

def raw (Q : QuotientTransport) {p q : List Int} (r : Rel p q) :
    SameResultRows ((run p).map (fun z=>removedRows z.2.trace))
      ((run q).map (fun z=>removedRows z.2.trace)) := by
  unfold run
  split
  · rename_i h
    split
    · exact .none
    · rename_i j e
      cases (source_scan r).symm.trans h |>.symm.trans e
  · rename_i i h
    split
    · rename_i e
      cases (source_scan r).symm.trans h |>.symm.trans e
    · exact .some (rows_of_traces Q _ _ r)

#print axioms rows_of_traces
#print axioms raw
end CoefficientPole.MasonStripRowsTransport
