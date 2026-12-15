import MasonDerivativeStrip1350
set_option autoImplicit false
namespace CoefficientPole.StockDerivativeStrip
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients last_exact)
open IntegerDegree (Degree)
open SignedOrderCore PairArithmetic
open FinitePolynomialPacking (eval_identical product_degree)
open IntegerVanishing (product_nonzero)

private theorem scalarEval (x a : Int) : eval x [a]=a := by
  change a+x*0=a
  rw [Int.mul_zero,Int.add_zero]

def jointStock {p t : List Int} {n len : Nat} : Trace p n t len → Int
  | .stop _ => 1
  | .hop _ C _ T => jointStock T * C.original.stock

def removedRows {p t : List Int} {n len : Nat} : Trace p n t len → List (List Int)
  | .stop _ => []
  | .hop _ C _ T => C.original.q :: removedRows T

def orderedProduct : List (List Int) → List Int
  | [] => [1]
  | a::r => product a (orderedProduct r)

theorem stocks_live {p t : List Int} {n len : Nat} (T : Trace p n t len) :
    jointStock T≠0 := by
  induction T with
  | stop _ =>
    change (1:Int)≠0
    decide
  | hop _ C _ T ih => exact product_nonzero ih C.original.live

theorem rows_count {p t : List Int} {n len : Nat} (T : Trace p n t len) :
    (removedRows T).length=len := by
  induction T with
  | stop _ => rfl
  | hop _ _ _ _ ih => exact congrArg Nat.succ ih

theorem recombine_eval {p t : List Int} {n len : Nat} (T : Trace p n t len) (x : Int) :
    jointStock T*eval x p=eval x t*eval x (orderedProduct (removedRows T)) := by
  induction T with
  | @stop s _ =>
    change 1*eval x s=eval x s*eval x [1]
    rw [scalarEval,timesComm (eval x s) 1]
  | @hop p last k j h D C drop tail ih =>
    have e := eval_identical _ _ C.original.exact x
    rw [scale_eval,product_eval] at e
    change (jointStock tail*C.original.stock)*eval x p=
      eval x last*eval x (product C.original.q (orderedProduct (removedRows tail)))
    rw [slide (jointStock tail),e,←slide (jointStock tail),ih,slide (eval x last),
      product_eval,timesComm (eval x (orderedProduct (removedRows tail)))]

theorem recombine {p t : List Int} {n len : Nat} (T : Trace p n t len) :
    ∀ k,coefficients (scale (jointStock T) p) k =
      coefficients (product t (orderedProduct (removedRows T))) k := by
  apply eval_identifies
  intro x
  rw [scale_eval,product_eval,recombine_eval T x]

theorem constant_readout {t : List Int} (D : Degree (coefficients t) 0) (x : Int) :
    eval x t=coefficients t 0 := by
  have z (k : Nat) : coefficients t k=coefficients [coefficients t 0] k := by
    cases k with
    | zero => rfl
    | succ k => exact D.1 _ (Nat.zero_lt_succ k)
  exact (eval_identical _ _ z x).trans (scalarEval x _)

theorem terminal_stock {p t : List Int} {n len : Nat} (T : Trace p n t len) :
    coefficients t 0≠0 ∧ ∀ k,coefficients (scale (jointStock T) p) k =
      coefficients (scale (coefficients t 0) (orderedProduct (removedRows T))) k := by
  have D := (last_exact t 0).mp (terminal_exact T)
  refine ⟨D.2,?_⟩
  apply eval_identifies
  intro x
  rw [scale_eval,scale_eval,recombine_eval T x,constant_readout D x]

#print axioms stocks_live
#print axioms rows_count
#print axioms recombine
#print axioms terminal_stock
end CoefficientPole.StockDerivativeStrip

