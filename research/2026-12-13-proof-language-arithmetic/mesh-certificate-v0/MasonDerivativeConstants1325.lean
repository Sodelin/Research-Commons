import MasonDerivativeQuotient1310
import MasonSplitDegreeSelection
set_option autoImplicit false
namespace CoefficientPole.DerivativeQuotient
open IntegerRowArithmetic (product)
open StockPolynomialPacking (Bezout packPair stock_degree_budget)
open GlobalWronskianRow (row)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open DerivativeCommonFactors (Common)

/-- Degree zero on the right is allowed: its derivative term vanishes.
    Positive degree on the left is used for nonzeroness of the Wronskian. -/
theorem three_budget_live_left (a b c ga gb gc : List Int) {i j u v w : Nat}
    (da : Degree (coefficients a) (i+1)) (db : Degree (coefficients b) j)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (source : Bezout a b)
    (A : Common ga a) (B : Common gb b) (C : Common gc c)
    (ab : Bezout ga gb) (abc : Bezout (product ga gb) gc)
    (gA : Degree (coefficients ga) u) (gB : Degree (coefficients gb) v)
    (gC : Degree (coefficients gc) w) : u+v+w≤i+j := by
  let z := packPair abc (packPair ab (DerivativeCommonFactors.left ga a b A)
    (DerivativeCommonFactors.right gb a b B)) (DerivativeCommonFactors.sum gc a b c C rel)
  obtain ⟨k,h⟩ := StockWronskianNonzero.wronskian_live a b source da
  exact stock_degree_budget z
    (FinitePolynomialPacking.product_degree (FinitePolynomialPacking.product_degree gA gB) gC)
    (SplitDegreeSelection.arbitrary_pair_cap da.1 db.1 (Nat.succ_add i j)) h

theorem quotient_budget_live_left (a b c ga gb gc : List Int) {i j u v w ar br cr dc : Nat}
    (da : Degree (coefficients a) (i+1)) (db : Degree (coefficients b) j)
    (dd : Degree (coefficients c) dc)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (sourceAB : Bezout a b)
    (A : Common ga a) (B : Common gb b) (C : Common gc c)
    (gA : Degree (coefficients ga) u) (gB : Degree (coefficients gb) v)
    (gC : Degree (coefficients gc) w)
    (qa : Degree (coefficients A.original.q) ar)
    (qb : Degree (coefficients B.original.q) br)
    (qc : Degree (coefficients C.original.q) cr) : dc < ar+br+cr := by
  have ab := inheritBezout A.original B.original sourceAB
  have ac := inheritBezout A.original C.original (sourceAC rel sourceAB)
  have bc := inheritBezout B.original C.original (sourceBC rel sourceAB)
  have bd := three_budget_live_left a b c ga gb gc da db rel sourceAB A B C
      ab (RationalLinearBezout.product_left ac bc) gA gB gC
  have aeq := degree_split A.original da gA qa
  have beq := degree_split B.original db gB qb
  have ceq := degree_split C.original dd gC qc
  omega

#print axioms three_budget_live_left
#print axioms quotient_budget_live_left
end CoefficientPole.DerivativeQuotient

