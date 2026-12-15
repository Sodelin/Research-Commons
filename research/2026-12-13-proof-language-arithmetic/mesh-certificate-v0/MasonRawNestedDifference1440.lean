import MasonRawNestedRadicals1435
set_option autoImplicit false
namespace CoefficientPole.StockNestedDifference
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients last_exact diffList)
open IntegerDegree (Degree)
open IntegerPseudoEuclid (Live)
open StockPolynomialPacking (Divides Bezout)
open FinitePolynomialPacking (eval_identical)
open StockSquarefree (Squarefree clean_guard)
open MasonRawNestedRadicals (Q adjacent)
open StockDerivativeStrip (next)
open SignedOrderCore PairArithmetic
open IntegerVanishing (product_nonzero)

private theorem scalar (x z : Int) : eval x [z]=z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

private theorem stocked_derivative {d p : List Int} (A : Divides d p) (x : Int) :
    A.stock*eval x (diffList p)=eval x (diffList d)*eval x A.q+eval x d*eval x (diffList A.q) := by
  have e := eval_identical _ _ (ActualStockGcdAlias.diff_alias A.exact) x
  have z := eval_identical (diffList (scale A.stock p)) (scale A.stock (diffList p))
      (fun k=>(ActualStockScale.diff_scaled (scale_coeff _ p) k).trans (scale_coeff _ _ _).symm) x
  rw [scale_eval] at z
  rw [z,PolynomialPowerWronskian.dprod_eval] at e
  exact e

/-- A factor of a stock-squarefree row is squarefree. The transformed
    Bézout cofactors are explicit and no factor search is used. -/
def factorWitness {d p : List Int} (B : Divides d p) (S : Squarefree p) :
    Bezout d (diffList d) := by
  let H := IntegerPseudoEuclid.constant_bezout p (diffList p) ((last_exact _ _).mp S)
  let u := plus (product B.q H.u) (product (diffList B.q) H.v)
  let v := product B.q H.v
  refine ⟨B.stock*H.stock,product_nonzero B.live H.live,u,v,?_⟩
  apply eval_identifies
  intro x
  have a := eval_identical _ _ B.exact x
  rw [scale_eval,product_eval] at a
  have e := stocked_derivative B x
  have h := eval_identical _ _ H.exact x
  rw [plus_eval,product_eval,product_eval,scalar] at h
  rw [plus_eval,product_eval,product_eval,scalar]
  unfold u v
  rw [plus_eval,product_eval,product_eval,product_eval,distribute,
    ←slide (eval x d),←slide (eval x d),←slide (eval x (diffList d)),←a,
    asc,←distributeLeft,comm (eval x d*eval x (diffList B.q)),
    ←e,slide B.stock,slide B.stock,←distribute,h]

def difference (p : List Int) (hp : Live p) : List Int :=
  (adjacent p hp).q

def differenceCoprime (p : List Int) (hp : Live p) :
    Bezout (Q (next p)) (difference p hp) :=
  MasonSquarefreeSplit.split_coprime (adjacent p hp) (MasonYunRawSquarefree.actual p hp)

theorem differenceSquarefree (p : List Int) (hp : Live p) : Squarefree (difference p hp) :=
  clean_guard (factorWitness (MasonSquarefreeSplit.swapped (adjacent p hp))
    (MasonYunRawSquarefree.actual p hp))

/-- Any equally valid stock division (even with arbitrary nonprimitive
    integer scaling) represents the same difference up to nonzero stock. -/
def quotients_agree {d p : List Int} {i : Nat} (D : Degree (coefficients d) i)
    (A B : Divides d p) : MasonStripScale.Rel A.q B.q := by
  refine ⟨B.stock,A.stock,B.live,A.live,fun k=>?_⟩
  have C : ∀ x,eval x d * eval x (scale B.stock A.q)=
      eval x d * eval x (scale A.stock B.q) := by
    intro x
    have a := eval_identical _ _ A.exact x
    have b := eval_identical _ _ B.exact x
    rw [scale_eval,product_eval] at a b
    rw [scale_eval,scale_eval,switch (eval x d) B.stock,switch (eval x d) A.stock,
      ←a,←b,←slide B.stock,←slide A.stock,timesComm B.stock A.stock]
  have e := StockScalarProportionality.cancel_product D C k
  exact (scale_coeff _ _ _).symm.trans (e.trans (scale_coeff _ _ _))

#print axioms factorWitness
#print axioms differenceCoprime
#print axioms differenceSquarefree
#print axioms quotients_agree
end CoefficientPole.StockNestedDifference

