import MasonComputedCofactors1420
import MasonStockScale1335
set_option autoImplicit false
namespace CoefficientPole.StockYunDelta
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open IntegerPseudoEuclid (combine)
open ListDegree (diffList)
open FinitePolynomialPacking (eval_identical)
open SignedOrderCore PairArithmetic

/-- Denominator-free Yun residual identity on the actual raw quotient
    rows. This identity is not yet general squarefreeness. -/
theorem delta (p : List Int) (x : Int) :
    let G := (combine p (diffList p)).row
    let A := ActualStockGcd.derivativeCommon p
    eval x G*(A.original.stock*eval x A.derived.q - A.derived.stock*eval x (diffList A.original.q)) =
      A.derived.stock*(eval x (diffList G)*eval x A.original.q) := by
  intro G A
  let s := A.original.stock
  let t := A.derived.stock
  have e := ActualStockGcdAlias.diff_alias A.original.exact
  have d := eval_identical _ _ e x
  have dT := eval_identical _ _ A.derived.exact x
  rw [scale_eval,product_eval] at dT
  have L : eval x (diffList (scale s p)) = s*eval x (diffList p) := by
    have z := eval_identical (diffList (scale s p)) (scale s (diffList p))
      (fun k=>(ActualStockScale.diff_scaled (scale_coeff s p) k).trans (scale_coeff _ _ _).symm) x
    rw [scale_eval] at z
    exact z
  rw [L,PolynomialPowerWronskian.dprod_eval] at d
  change eval x G*(s*eval x A.derived.q-t*eval x (diffList A.original.q))=
    t*(eval x (diffList G)*eval x A.original.q)
  have left : eval x G*(s*eval x A.derived.q)= s*(t*eval x (diffList p)) := by
    rw [switch (eval x G) s,←dT]
  have h : t*(eval x G*eval x (diffList A.original.q)) =
      eval x G*(t*eval x (diffList A.original.q)) := switch _ _ _
  rw [timesComm (eval x G),subTimes,timesComm _ (eval x G),timesComm _ (eval x G),left,switch s t,d,
    distribute,←h,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

#print axioms delta
end CoefficientPole.StockYunDelta
