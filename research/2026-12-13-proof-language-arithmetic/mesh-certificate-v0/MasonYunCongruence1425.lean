import MasonYunDelta1420
set_option autoImplicit false
namespace CoefficientPole.MasonYunCongruence
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open IntegerPseudoEuclid (combine Live)
open ListDegree (diffList coefficients lastDegree last_exact)
open StockPolynomialPacking (Divides stock_degree_budget)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)
open StockLinearClosure (linear clearScale commonGreatest)
open FinitePolynomialPacking (eval_identical)

private theorem constant (x t : Int) : eval x [t]=t := by
  change t+x*0=t
  rw [Int.mul_zero,Int.add_zero]

def extendRight {D P : List Int} (O : Divides D P) (R : List Int) :
    Divides D (product P R) :=
  ⟨O.stock,O.live,product O.q R,by
    apply eval_identifies
    intro x
    have e := eval_identical _ _ O.exact x
    rw [scale_eval,product_eval] at e
    rw [scale_eval,product_eval,product_eval,←slide,e,slide,product_eval]⟩

def extendLeft {D P : List Int} (O : Divides D P) (R : List Int) :
    Divides D (product R P) :=
  ⟨O.stock,O.live,product R O.q,by
    apply eval_identifies
    intro x
    have e := eval_identical _ _ O.exact x
    rw [scale_eval,product_eval] at e
    rw [scale_eval,product_eval,product_eval,switch O.stock, e,switch (eval x R),product_eval]⟩

abbrev G (p : List Int) := (combine p (diffList p)).row
abbrev Q (p : List Int) := (ActualStockGcd.derivativeCommon p).original.q
abbrev H (p : List Int) := (ActualStockGcd.derivativeCommon p).derived.q

private theorem clear_identity (p : List Int) (x : Int) :
    let A := ActualStockGcd.derivativeCommon p
    A.original.stock*(eval x (G p)*eval x (H p)) =
      (eval x (diffList (G p))*eval x (Q p))*A.derived.stock+
      (eval x (G p)*eval x (diffList (Q p)))*A.derived.stock := by
  intro A
  have z := StockYunDelta.delta p x
  change eval x (G p)*(A.original.stock*eval x (H p)-
    A.derived.stock*eval x (diffList (Q p))) =
    A.derived.stock*(eval x (diffList (G p))*eval x (Q p)) at z
  rw [timesComm (eval x (G p)),subTimes, timesComm _ (eval x (G p)),
    timesComm _ (eval x (G p)),switch (eval x (G p)) A.original.stock,
    switch (eval x (G p)) A.derived.stock] at z
  have s := congrArg (fun a : Int => a+A.derived.stock*(eval x (G p)*eval x (diffList (Q p)))) z
  change (A.original.stock*(eval x (G p)*eval x (H p)) -
    A.derived.stock*(eval x (G p)*eval x (diffList (Q p))))+
    A.derived.stock*(eval x (G p)*eval x (diffList (Q p))) = _ at s
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero,timesComm A.derived.stock
    (eval x (diffList (G p))*eval x (Q p)), timesComm A.derived.stock
    (eval x (G p)*eval x (diffList (Q p)))] at s
  exact s

/-- Among stock divisors of Q, the rows G·Q' and G admit precisely
    the same divisors. No squarefreeness of Q is assumed. -/
def transfer {p D : List Int} (live : Live p) (q : Divides D (Q p))
    (d : Divides D (product (G p) (diffList (Q p)))) :
    Divides D (G p) := by
  let A := ActualStockGcd.derivativeCommon p
  let X := extendLeft q (diffList (G p))
  let t := A.derived.stock
  let s := A.original.stock
  have dGH : Divides D (product (G p) (H p)) := by
    apply clearScale A.original.live
    apply linear X d [t] [t]
    intro x
    rw [scale_eval,product_eval,product_eval,product_eval,constant]
    exact clear_identity p x
  exact commonGreatest (fun x=>product_eval _ _ _) (fun x=>product_eval _ _ _)
    (StockComputedCofactors.derivative_pair p live) (extendLeft q (G p)) dGH

def reverse {p D : List Int} (d : Divides D (G p)) :
    Divides D (product (G p) (diffList (Q p))) :=
  extendRight d (diffList (Q p))

theorem actual_gcd_degree (p : List Int) (live : Live p) :
    lastDegree (combine (Q p) (product (G p) (diffList (Q p)))).row =
      lastDegree (combine (Q p) (G p)).row := by
  let L := combine (Q p) (product (G p) (diffList (Q p)))
  let R := combine (Q p) (G p)
  let J := StockQuotientDegree.derivativeDegrees p live
  have q : Live (Q p) := ⟨J.quotient,J.quotientExact.2⟩
  have l := ActualStockGcd.common_receipts (Q p) (product (G p) (diffList (Q p)))
  have r := ActualStockGcd.common_receipts (Q p) (G p)
  cases a : lastDegree L.row with
  | none => exact False.elim ((StockQuotientDegree.stock_live_factors l.1 q).1 a)
  | some i =>
    cases b : lastDegree R.row with
    | none => exact False.elim ((StockQuotientDegree.stock_live_factors r.1 q).1 b)
    | some j =>
      have A := (last_exact L.row i).mp a
      have B := (last_exact R.row j).mp b
      exact congrArg some (MasonCoprimeGuardClean.canonical_degree A B l.1
        (transfer live l.1 l.2)
        (fun e f=>ActualStockGcd.greatest_receipt e (reverse f)))

#print axioms actual_gcd_degree
#print axioms extendRight
#print axioms extendLeft
#print axioms clear_identity
#print axioms transfer
#print axioms reverse
end CoefficientPole.MasonYunCongruence
