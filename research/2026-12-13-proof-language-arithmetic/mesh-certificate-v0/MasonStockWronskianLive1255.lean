import MasonStockPacking1250
import MasonFiniteFactorDegrees
import MasonSplitDegreeSelection
set_option autoImplicit false
namespace CoefficientPole.StockWronskianNonzero
open IntegerSynthetic (eval)
open StockPolynomialPacking
open GlobalWronskianRow
open IntegerRowArithmetic
open FinitePolynomialPacking (eval_identical)
open ListDegree (coefficients diffList)
open IntegerDegree (Degree)
open PairArithmetic SignedOrderCore

private theorem oneRow (x k : Int) : eval x [k]=k := by
  change k+x*0=k
  rw [Int.mul_zero,Int.add_zero]

private theorem oneRight (a : Int) : a*1=a := (timesComm _ _).trans (Int.one_mul _)

theorem row_eval (x : Int) (a b : List Int) :
    eval x (row a b)=eval x (diffList a)*eval x b-eval x a*eval x (diffList b) := by
  rw [row,plus_eval,scale_eval,product_eval,product_eval,Int.sub_eq_add_neg,
    timesComm (-1),timesNeg,oneRight]

private theorem balance (x : Int) (a b : List Int) (z : eval x (row a b)=0) :
    eval x (diffList a)*eval x b=eval x a*eval x (diffList b) := by
  rw [row_eval] at z
  let s := eval x a*eval x (diffList b)
  have h := congrArg (fun t : Int=>t+s) z
  change (eval x (diffList a)*eval x b-s)+s=0+s at h
  rw [Int.sub_eq_add_neg,asc,comm (-s),inverse,Int.add_zero,comm 0,Int.add_zero] at h
  exact h

/-- If W(a,b) vanishes coefficientwise, a divides a nonzero scalar
    times its derivative whenever the source a,b has a stock Bézout line. -/
def derivative_receipt (a b : List Int) (be : Bezout a b)
    (zero : ∀ j,coefficients (row a b) j=0) : Divides a (diffList a) where
  stock := be.stock
  live := be.live
  q := plus (product be.u (diffList a)) (product be.v (diffList b))
  exact := by
    apply eval_identifies
    intro x
    have left := balance x a b ((eval_identical (row a b) [] zero x).trans rfl)
    have stock := (eval_identical _ [be.stock] be.exact x).trans (oneRow x be.stock)
    rw [plus_eval,product_eval,product_eval] at stock
    rw [scale_eval,product_eval,plus_eval,product_eval,product_eval,distribute,←stock,distributeLeft]
    have swap₀ : (eval x a*eval x be.u)*eval x (diffList a) =
        eval x a*(eval x be.u*eval x (diffList a)) := slide _ _ _
    have swap₁ : (eval x b*eval x be.v)*eval x (diffList a) =
        eval x a*(eval x be.v*eval x (diffList b)) := by
      rw [timesComm (eval x b) (eval x be.v),slide,timesComm (eval x b) (eval x (diffList a)),
        left,switch (eval x be.v) (eval x a)]
    rw [swap₀,swap₁]

theorem wronskian_live (a b : List Int) (be : Bezout a b) {i : Nat}
    (D : Degree (coefficients a) (i+1)) :
    ∃ k,coefficients (row a b) k≠0 := by
  cases h : ListDegree.lastDegree (row a b) with
  | some k => exact ⟨k,((ListDegree.last_exact _ _).mp h).2⟩
  | none =>
    have z := ListDegree.last_spec (row a b)
    rw [h] at z
    have e : ListDegree.lastDegree a=some (i+1) := (ListDegree.last_exact _ _).mpr D
    have d : Degree (coefficients (diffList a)) i :=
      (ListDegree.last_exact _ _).mp ((ListDegree.diff_last _ _).mpr e)
    exact False.elim (Nat.not_succ_le_self i (stock_degree_budget (derivative_receipt a b be z) D d.1 d.2))

#print axioms row_eval
#print axioms derivative_receipt
#print axioms wronskian_live
end CoefficientPole.StockWronskianNonzero
