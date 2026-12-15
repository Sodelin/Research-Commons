import MasonStripDegreeBudget1400
import MasonStripRecombine1400
set_option autoImplicit false
namespace CoefficientPole.MasonStripLedger
open StockDerivativeStrip (Trace removedRows)
open MasonStripDegreeBudget (budget current removedTotal)
open ListDegree (lastDegree last_exact coefficients)

theorem exact_reads {p t : List Int} {d h : Nat} (T : Trace p d t h) :
    (removedRows T).map lastDegree = (budget T).amounts.map some := by
  induction T with
  | stop _ => rfl
  | @hop p last n k h D C drop tail ih =>
    let stock := StockQuotientDegree.recover C.original ⟨n+1,D.2⟩
    change lastDegree C.original.q :: (removedRows tail).map lastDegree =
      some stock.quotient :: (budget tail).amounts.map some
    rw [(last_exact _ _).mpr stock.quotientExact,ih]

theorem emitted_profile {p t : List Int} {d h : Nat} (T : Trace p d t h) :
    ∃ ds : List Nat, (removedRows T).map lastDegree = ds.map some ∧
      ds.length=h ∧ removedTotal ds=d ∧ (∀ k,k∈ds → 0<k) :=
  ⟨(budget T).amounts,exact_reads T,(budget T).length_exact,(budget T).total_exact,(budget T).each_positive⟩

#print axioms exact_reads
#print axioms emitted_profile
end CoefficientPole.MasonStripLedger
