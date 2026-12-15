import MasonStockProportional1345
import MasonStockSquarefree1330
set_option autoImplicit false
namespace CoefficientPole.StockComputedCofactors
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open IntegerPseudoEuclid (combine Live)
open ListDegree (coefficients lastDegree last_exact last_spec diffList)
open IntegerDegree (Degree)
open StockPolynomialPacking (Bezout Divides)
open FinitePolynomialPacking (eval_identical)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)

private theorem scalar (x z : Int) : eval x [z]=z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

private theorem shuffle4 (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

/-- The concrete quotients emitted by the stocks of the raw Euclidean gcd
    are coprime over nonzero integer stocks. Unlike squarefreeness, this
    only compares the two ordinary quotients of the two original rows. -/
def cofactors (p q : List Int) (live : Live p ∨ Live q) :
    let A := ActualStockGcd.common_receipts p q
    Bezout A.1.q A.2.q := by
  let g := combine p q
  let A := (ActualStockGcd.common_receipts p q).1
  let B := (ActualStockGcd.common_receipts p q).2
  let s := A.stock*B.stock
  let u := scale B.stock g.u
  let v := scale A.stock g.v
  let L := plus (product A.q u) (product B.q v)
  have liveG := IntegerPseudoEuclid.combine_live p q live
  have rel (x : Int) : eval x g.row*eval x L=eval x g.row*eval x [s] := by
    have a := eval_identical _ _ A.exact x
    have b := eval_identical _ _ B.exact x
    rw [scale_eval,product_eval] at a b
    have r := IntegerPseudoEuclid.run_rep (IntegerPseudoDivision.measure q) p q x
    change eval x g.row=eval x p*eval x g.u+eval x q*eval x g.v at r
    have e₁ : eval x g.row*(eval x A.q*(B.stock*eval x g.u)) =
        s*(eval x p*eval x g.u) := by
      rw [←slide (eval x g.row),←a]
      change (A.stock*eval x p)*(B.stock*eval x g.u)=_
      exact shuffle4 _ _ _ _
    have e₂ : eval x g.row*(eval x B.q*(A.stock*eval x g.v)) =
        s*(eval x q*eval x g.v) := by
      rw [←slide (eval x g.row),←b]
      change (B.stock*eval x q)*(A.stock*eval x g.v)=(A.stock*B.stock)*(eval x q*eval x g.v)
      rw [shuffle4,timesComm B.stock A.stock]
    change eval x g.row*eval x (plus (product A.q (scale B.stock g.u))
      (product B.q (scale A.stock g.v)))=eval x g.row*eval x [s]
    rw [plus_eval,product_eval,product_eval,scale_eval,scale_eval,distribute,
      e₁,e₂,←distribute,←r,scalar,timesComm s]
  refine ⟨s,product_nonzero A.live B.live,u,v,?_⟩
  cases d : lastDegree g.row with
  | none =>
    obtain ⟨k,H⟩ := liveG
    have z := last_spec g.row
    rw [d] at z
    exact False.elim (H (z k))
  | some n => exact StockScalarProportionality.cancel_product ((last_exact _ _).mp d) rel

def derivative_pair (p : List Int) (live : Live p) :
    let A := ActualStockGcd.derivativeCommon p
    Bezout A.original.q A.derived.q := cofactors p (diffList p) (.inl live)

theorem derivative_pair_scan (p : List Int) (live : Live p) :
    let A := ActualStockGcd.derivativeCommon p
    lastDegree (combine A.original.q A.derived.q).row=some 0 :=
  StockSquarefree.clean_guard (derivative_pair p live)

#print axioms cofactors
#print axioms derivative_pair
#print axioms derivative_pair_scan
end CoefficientPole.StockComputedCofactors

