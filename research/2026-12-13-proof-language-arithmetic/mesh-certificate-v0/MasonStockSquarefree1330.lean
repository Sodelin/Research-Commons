import MasonCoprimeGuard1320
import MasonDerivativeConstantsClean1325
set_option autoImplicit false
namespace CoefficientPole.StockSquarefree
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList lastDegree)
open IntegerPseudoEuclid (combine constant_bezout)
open StockPolynomialPacking (Bezout)
open RationalLinearBezout (swap product_left)
open SignedOrderCore PairArithmetic
open FinitePolynomialPacking (eval_identical)

def transport {p q r : List Int} (e : ∀ x, eval x q=eval x r)
    (h : Bezout p q) : Bezout p r :=
  ⟨h.stock,h.live,h.u,h.v,by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,←e]
    have b := eval_identical _ _ h.exact x
    rw [plus_eval,product_eval,product_eval] at b
    exact b⟩

/-- Changing a right row by a multiple of the unchanged left row. -/
def absorb {p q : List Int} (r : List Int) (h : Bezout p q) :
    Bezout p (plus q (product p r)) :=
  ⟨h.stock,h.live,PolynomialPowerWronskian.minusRow h.u (product r h.v),h.v,by
    apply eval_identifies
    intro x
    have b := eval_identical _ _ h.exact x
    rw [plus_eval,product_eval,product_eval] at b
    rw [plus_eval,product_eval,product_eval,PolynomialPowerWronskian.minusRow,plus_eval,scale_eval,
      product_eval,plus_eval,product_eval,distribute,distributeLeft,timesComm (-1),timesNeg,
      timesComm _ 1,Int.one_mul,timesNeg,slide]
    rw [asc,←asc (-(eval x p*(eval x r*eval x h.v))),comm (-(eval x p*(eval x r*eval x h.v))),
      asc (eval x q*eval x h.v),comm (-(eval x p*(eval x r*eval x h.v))),inverse,Int.add_zero]
    exact b⟩

/-- Construction on integer coefficient rows with nonzero scalar stocks.
    No factorization or gcd oracle is used to synthesize the output line. -/
def productWitness {p q : List Int} (a : Bezout p (diffList p))
    (b : Bezout q (diffList q)) (cross : Bezout p q) :
    Bezout (product p q) (diffList (product p q)) :=
  let L := absorb (diffList q) (swap (product_left (swap a) (swap cross)))
  let R := absorb (diffList p) (swap (product_left (swap b) cross))
  let A := transport (fun x=>by
    rw [plus_eval,product_eval,product_eval,PolynomialPowerWronskian.dprod_eval]) L
  let B := transport (fun x=>by
    rw [plus_eval,product_eval,product_eval,PolynomialPowerWronskian.dprod_eval,
      timesComm (eval x (diffList q)) (eval x p),
      timesComm (eval x q) (eval x (diffList p)),comm]) R
  product_left A B

theorem clean_guard {p q : List Int} (h : Bezout p q) : lastDegree (combine p q).row = some 0 := by
  let g := (combine p q).row
  have live := IntegerPseudoEuclid.combine_live p q (MasonCoprimeGuard.bezout_live h)
  let both := ActualStockGcd.common_receipts p q
  let b := DerivativeQuotient.inheritBezoutClean both.1 both.2 h
  let t := MasonCoprimeGuard.toStockConstant b
  cases e : lastDegree g with
  | none =>
    obtain ⟨k,nz⟩ := live
    have f := ListDegree.last_spec g
    rw [e] at f
    exact False.elim (nz (f k))
  | some d =>
    have dg := (ListDegree.last_exact g d).mp e
    have cap : IntegerDegree.Bound (ListDegree.coefficients [b.stock]) 0 := by
      intro k hk
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl _ hk)
      | succ k => rfl
    have bound := StockPolynomialPacking.stock_degree_budget t dg cap (k:=0) b.live
    exact congrArg some (Nat.le_zero.mp bound)

def Squarefree (p : List Int) : Prop := lastDegree (combine p (diffList p)).row=some 0

theorem product_squarefree {p q : List Int} (a : Squarefree p) (b : Squarefree q)
    (cross : lastDegree (combine p q).row=some 0) : Squarefree (product p q) :=
  clean_guard (productWitness
    (constant_bezout _ _ ((ListDegree.last_exact _ _).mp a))
    (constant_bezout _ _ ((ListDegree.last_exact _ _).mp b))
    (constant_bezout _ _ ((ListDegree.last_exact _ _).mp cross)))

#print axioms clean_guard
#print axioms transport
#print axioms absorb
#print axioms productWitness
#print axioms product_squarefree
end CoefficientPole.StockSquarefree

