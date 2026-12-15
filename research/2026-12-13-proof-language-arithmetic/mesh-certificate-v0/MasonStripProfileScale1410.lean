import MasonStripRunScale1405
import MasonStripState1405
set_option autoImplicit false
namespace CoefficientPole.MasonStripProfileScale
open MasonStripScale (Rel traceDegree same_degree next_rel)
open MasonStripRunScale (source_scan)
open StockDerivativeStrip (Trace removedRows run snapshots)
open StockQuotientDegree (recover)
open MasonStripDegreeBudget (budget)
open MasonStripState (readDegrees)
open ListDegree (lastDegree last_exact coefficients)

private theorem cancelNat (k : Nat) {a b : Nat} (e : k+a=k+b) : a=b := by
  induction k with
  | zero => exact (Nat.zero_add _).symm.trans (e.trans (Nat.zero_add _))
  | succ k ih =>
    rw [Nat.succ_add,Nat.succ_add] at e
    exact ih (Nat.succ.inj e)

theorem same_budget {p z q w : List Int} {nn hh mm kh : Nat}
    (T : Trace p nn z hh) (U : Trace q mm w kh) (r : Rel p q) :
    (budget T).amounts = (budget U).amounts := by
  induction T generalizing q w mm kh with
  | stop P =>
    cases U with
    | stop Q => rfl
    | hop Q C d U =>
      cases same_degree r P Q
  | @hop p last n k h P C d T ih =>
    cases U with
    | stop Q =>
      cases same_degree r P Q
    | @hop q last' m j v Q E e U =>
      let A := recover C.original ⟨n+1,P.2⟩
      let B := recover E.original ⟨m+1,Q.2⟩
      have x := same_degree r P Q
      have r' := next_rel r (traceDegree T) ⟨_,P.2⟩
      have y := same_degree r' (traceDegree T) (traceDegree U)
      have a := DerivativeQuotient.degree_split C.original P (traceDegree T) A.quotientExact
      have b := DerivativeQuotient.degree_split E.original Q (traceDegree U) B.quotientExact
      have ab : A.quotient=B.quotient :=
        cancelNat k (a.symm.trans (x.trans (b.trans (congrArg (· + B.quotient) y.symm))))
      change A.quotient :: (budget T).amounts = B.quotient :: (budget U).amounts
      rw [ab,ih U r']

theorem actual_rows {p z q w : List Int} {nn hh mm kh : Nat}
    (T : Trace p nn z hh) (U : Trace q mm w kh) (r : Rel p q) :
    (removedRows T).map lastDegree = (removedRows U).map lastDegree :=
  (MasonStripLedger.exact_reads T).trans
    ((congrArg (List.map some) (same_budget T U r)).trans (MasonStripLedger.exact_reads U).symm)

theorem actual_raw {p q : List Int} (r : Rel p q) :
    (run p).map (fun z=>(removedRows z.2.trace).map lastDegree) =
      (run q).map (fun z=>(removedRows z.2.trace).map lastDegree) := by
  unfold run
  split
  · rename_i h
    split
    · rfl
    · rename_i j eq
      cases (source_scan r).symm.trans h |>.symm.trans eq
  · rename_i i h
    split
    · rename_i eq
      cases (source_scan r).symm.trans h |>.symm.trans eq
    · exact congrArg some (actual_rows _ _ r)

#print axioms same_budget
#print axioms actual_rows
#print axioms actual_raw
end CoefficientPole.MasonStripProfileScale
