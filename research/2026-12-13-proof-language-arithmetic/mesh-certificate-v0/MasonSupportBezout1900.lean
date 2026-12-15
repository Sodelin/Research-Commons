import MasonSquarefreeSupport1900
set_option autoImplicit false
namespace CoefficientPole.MasonSupportBezout
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)
open StockDerivativeStrip (orderedProduct)
open RationalLinearBezout (swap product_left)
open StockSquarefree (Squarefree clean_guard product_squarefree)
open IntegerPseudoEuclid (constant_bezout)

private def unitBez (p : List Int) : Bezout [1] p :=
  ⟨1,by decide,[1],[],by
    apply IntegerRowArithmetic.eval_identifies
    intro x
    rw [IntegerRowArithmetic.plus_eval,IntegerRowArithmetic.product_eval,IntegerRowArithmetic.product_eval]
    have X : IntegerSynthetic.eval x [1] = 1 := by
      change 1+x*0=1
      rw [Int.mul_zero,Int.add_zero]
    rw [X]
    change (1:Int)*1+IntegerSynthetic.eval x p*0=1
    rw [Int.mul_zero,Int.add_zero,Int.one_mul]⟩

def coprimeProduct {p : List Int} :
    {xs : List (List Int)} → Each (Bezout p ·) xs → Bezout p (orderedProduct xs)
  | [], .nil => swap (unitBez p)
  | _::_, .cons h t => swap (product_left (swap h) (swap (coprimeProduct t)))

theorem squarefreeProduct {xs : List (List Int)} (P : Pairwise xs)
    (S : ∀ p, p∈xs → Squarefree p) : Squarefree (orderedProduct xs) := by
  induction P with
  | nil => rfl
  | cons T R ih =>
    exact product_squarefree (S _ (.head _)) (ih (fun p h=>S p (.tail _ h))) (clean_guard (coprimeProduct T))

def exactBezout {p : MasonGeneralRationalABC.Row} (B : MasonRawMultiplicityBasis.Basis p.num) :
    Bezout (MasonSquarefreeSupport.support B).num (ListDegree.diffList (MasonSquarefreeSupport.support B).num) :=
  constant_bezout _ _ ((ListDegree.last_exact _ _).mp (squarefreeProduct B.pairwise B.squarefree))

#print axioms squarefreeProduct
#print axioms exactBezout
end CoefficientPole.MasonSupportBezout
