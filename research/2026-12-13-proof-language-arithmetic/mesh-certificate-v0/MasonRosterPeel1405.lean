import MasonRosterShape1345
set_option autoImplicit false
namespace CoefficientPole.StockRosterPeel
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients diffList)
open StockPolynomialPacking (Bezout Divides)
open PolynomialPowerWronskian (power)
open StockPowerInventory (Roster mergeDerivative)
open IntegerPseudoEuclid (combine)
open FinitePolynomialPacking (eval_identical)
open PairArithmetic SignedOrderCore

structure Peeled (g r : List Int) where
  p' : List Int
  g' : List Int
  r' : List Int
  h' : List Int
  roster : Roster p' g' r' h'
  exact : ∀ x,eval x p'=eval x g
  retains : Divides r' r

private def dropHead {r s : List Int} (f : List Int)
    (D : Divides r s) : Divides r (product f s) :=
  ⟨D.stock,D.live,product f D.q,by
    apply eval_identifies
    intro x
    have e := eval_identical _ _ D.exact x
    rw [scale_eval,product_eval] at e
    rw [scale_eval,product_eval,product_eval,product_eval,
      switch D.stock (eval x f),e,switch (eval x f) (eval x r)]⟩

private def retainHead {r s : List Int} (f : List Int)
    (D : Divides r s) : Divides (product f r) (product f s) :=
  ⟨D.stock,D.live,D.q,by
    apply eval_identifies
    intro x
    have e := eval_identical _ _ D.exact x
    rw [scale_eval,product_eval] at e
    rw [scale_eval,product_eval,product_eval,product_eval,
      switch D.stock (eval x f),e,←slide (eval x f)]⟩

def restrictCross {f r s : List Int} (D : Divides r s) (H : Bezout f s) : Bezout f r :=
  DerivativeQuotient.inheritBezoutClean (StockEuclideanTransfer.self f) D H

private theorem unitEval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

/-- Peel one layer of multiplicity: drop a factor with exponent 1, and
    decrement every larger exponent. The remaining radical divides the
    previous radical, which preserves all needed crossing receipts. -/
def peel {p g r h : List Int} (T : Roster p g r h) : Peeled g r :=
  match T with
  | .nil => ⟨[1],[1],[1],diffList [1],.nil,fun _=>rfl,StockEuclideanTransfer.self [1]⟩
  | .cons f 0 F C tail =>
    let A := peel tail
    ⟨A.p',A.g',A.r',A.h',A.roster,
      fun x=>by
        change eval x A.p'=eval x (product [1] _)
        rw [product_eval,unitEval,Int.one_mul]
        exact A.exact x,
      dropHead f A.retains⟩
  | .cons f (n+1) F C tail =>
    let A := peel tail
    ⟨product (power f (n+1)) A.p',product (power f n) A.g',product f A.r',
      mergeDerivative f A.r' A.h' (Int.ofNat (n+1)),
      .cons f n F (restrictCross A.retains C) A.roster,
      fun x=>by rw [product_eval,product_eval,A.exact x],
      retainHead f A.retains⟩

/-- The raw computed gcd row and the newly peeled represented source are
    equal under the exact nonzero scalar receipts; literal integer-row
    identity is not asserted. -/
theorem actual_peel {p g r h : List Int} (T : Roster p g r h) :
    ∃ s t : Int, s≠0 ∧ t≠0 ∧
      ∀ k,coefficients (scale s (combine p (diffList p)).row) k =
        coefficients (scale t (peel T).p') k := by
  let S := MasonRosterShape.actual_shape T
  refine ⟨S.s,S.t,S.liveS,S.liveT,?_⟩
  apply eval_identifies
  intro x
  rw [scale_eval,scale_eval,(peel T).exact x]
  exact S.gcd x

#print axioms restrictCross
#print axioms peel
#print axioms actual_peel
end CoefficientPole.StockRosterPeel

