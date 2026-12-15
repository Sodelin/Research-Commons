import MasonStockQuotientDegree
set_option autoImplicit false
namespace CoefficientPole.ActualStockGcdAlias
open ListDegree (lastDegree last_exact last_spec coefficients diffList diff_coeff)
open IntegerPseudoEuclid (combine Live)
open StockPolynomialPacking (Divides stock_degree_budget)
open IntegerRowArithmetic (scale_coeff product_coeff)
open ActualStockGcd (common_receipts greatest_receipt)
open StockQuotientDegree (stock_live_factors derivativeDegrees)
abbrev Alias (p q : List Int) := ∀ k, coefficients p k = coefficients q k

def moveSource {g p q : List Int} (A : Alias p q) (D : Divides g p) :
    Divides g q where
  stock := D.stock
  live := D.live
  q := D.q
  exact := fun k => (scale_coeff _ _ _).trans ((congrArg (fun x=>D.stock*x) (A k).symm).trans
    ((scale_coeff _ _ _).symm.trans (D.exact k)))

theorem scan_alias {p q : List Int} (h : Alias p q) : lastDegree p=lastDegree q := by
  cases a : lastDegree p with
  | none =>
    cases b : lastDegree q with
    | none => rfl
    | some j =>
      have hp := last_spec p
      rw [a] at hp
      exact False.elim (((last_exact q j).mp b).2 ((h j).symm.trans (hp j)))
  | some j =>
    have e := (last_exact p j).mp a
    exact ((last_exact q j).mpr ⟨fun k hk=>(h k).symm.trans (e.1 k hk),
      fun z=>e.2 ((h j).trans z)⟩).symm

theorem diff_alias {p q : List Int} (h : Alias p q) : Alias (diffList p) (diffList q) := by
  intro k
  rw [diff_coeff,diff_coeff]
  change _ * coefficients p (k+1) = _ * coefficients q (k+1)
  rw [h (k+1)]

theorem gcd_alias {p q p' q' : List Int} (a : Alias p p') (b : Alias q q')
    (hp : Live p) : lastDegree (combine p q).row = lastDegree (combine p' q').row := by
  let l := combine p q
  let r := combine p' q'
  have lP := (common_receipts p q).1
  have lQ := (common_receipts p q).2
  have rP := (common_receipts p' q').1
  have rQ := (common_receipts p' q').2
  have lr : Divides l.row r.row := greatest_receipt (moveSource a lP) (moveSource b lQ)
  have rl : Divides r.row l.row :=
    greatest_receipt (moveSource (fun k=>(a k).symm) rP) (moveSource (fun k=>(b k).symm) rQ)
  have hpl : Live p' := by
    obtain ⟨k,nz⟩ := hp
    exact ⟨k,fun z=>nz ((a k).trans z)⟩
  cases e : lastDegree l.row with
  | none => exact False.elim ((stock_live_factors lP hp).1 e)
  | some i =>
    cases f : lastDegree r.row with
    | none => exact False.elim ((stock_live_factors rP hpl).1 f)
    | some j =>
      have hi := (last_exact l.row i).mp e
      have hj := (last_exact r.row j).mp f
      exact congrArg some (Nat.le_antisymm
        (stock_degree_budget lr hi hj.1 hj.2) (stock_degree_budget rl hj hi.1 hi.2))

theorem derivative_quotient_alias {p q : List Int} (a : Alias p q) (hp : Live p) (hq : Live q) :
    lastDegree (ActualStockGcd.derivativeCommon p).original.q =
      lastDegree (ActualStockGcd.derivativeCommon q).original.q := by
  let P := derivativeDegrees p hp
  let Q := derivativeDegrees q hq
  have ps := (last_exact p P.source).mpr P.sourceExact
  have qs := (last_exact q Q.source).mpr Q.sourceExact
  have pg := (last_exact _ P.divisor).mpr P.divisorExact
  have qg := (last_exact _ Q.divisor).mpr Q.divisorExact
  have es := Option.some.inj (ps.symm.trans ((scan_alias a).trans qs))
  have eg := Option.some.inj (pg.symm.trans ((gcd_alias a (diff_alias a) hp).trans qg))
  have er := (StockQuotientDegree.quotient_sub _ P).trans
    ((congrArg (fun s=>s-P.divisor) es).trans
    ((congrArg (fun d=>Q.source-d) eg).trans (StockQuotientDegree.quotient_sub _ Q).symm))
  exact ((last_exact _ P.quotient).mpr P.quotientExact).trans
    ((congrArg some er).trans ((last_exact _ Q.quotient).mpr Q.quotientExact).symm)

#print axioms moveSource
#print axioms scan_alias
#print axioms diff_alias
#print axioms gcd_alias
#print axioms derivative_quotient_alias
end CoefficientPole.ActualStockGcdAlias
