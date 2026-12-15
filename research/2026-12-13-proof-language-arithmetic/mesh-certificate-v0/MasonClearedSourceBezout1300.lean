import MasonCrossStockProducts
import MasonNonlinearFixture1300
set_option autoImplicit false
namespace CoefficientPole.ClearedSourceBezout
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Bezout)
open FinitePolynomialPacking (eval_identical)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore

def transfer_cleared (a b p q : List Int) (s t : Int) (w : Bezout p q)
    (ha : ∀ k,coefficients (scale s a) k=coefficients p k)
    (hb : ∀ k,coefficients (scale t b) k=coefficients q k) : Bezout a b where
  stock := w.stock
  live := w.live
  u := scale s w.u
  v := scale t w.v
  exact := by
    apply eval_identifies
    intro x
    have A := eval_identical _ _ ha x
    have B := eval_identical _ _ hb x
    have H := eval_identical _ _ w.exact x
    rw [scale_eval] at A B
    rw [plus_eval,product_eval,product_eval] at H
    rw [plus_eval,product_eval,product_eval,scale_eval,scale_eval,switch (eval x a) s,
      switch (eval x b) t,←slide s,←slide t,A,B]
    exact H

#print axioms transfer_cleared
end CoefficientPole.ClearedSourceBezout
