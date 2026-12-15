import MasonDifferenceMeasure1440
set_option autoImplicit false
namespace CoefficientPole.StockQuotientRestock
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients)
open IntegerDegree (Degree)
open IntegerPseudoEuclid (Live)
open StockPolynomialPacking (Divides)
open FinitePolynomialPacking (eval_identical)
open MasonStripScale (Rel)
open MasonRawNestedRadicals (Q adjacent)
open StockDerivativeStrip (next)
open SignedOrderCore PairArithmetic
open IntegerVanishing (product_nonzero)

theorem eval_relation {p q : List Int} (E : Rel p q) (x : Int) :
    E.s*eval x p=E.t*eval x q := by
  have eq k := (scale_coeff E.s p k).trans ((E.eq k).trans (scale_coeff E.t q k).symm)
  have e := eval_identical _ _ eq x
  rw [scale_eval,scale_eval] at e
  exact e

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

/-- Both original rows may be independently restocked, and both exact
    division algorithms may use different stocks, without changing
    the quotient up to an explicit nonzero cross-scale relation. -/
def relate {d d' p p' : List Int} {i : Nat}
    (rd : Rel d d') (rp : Rel p p') (A : Divides d p) (B : Divides d' p')
    (dg : Degree (coefficients d) i) : Rel A.q B.q := by
  let l := rd.t*B.stock*rp.s
  let r := rd.s*A.stock*rp.t
  refine ⟨l,r,product_nonzero (product_nonzero rd.nt B.live) rp.ns,
    product_nonzero (product_nonzero rd.ns A.live) rp.nt,fun k=>?_⟩
  have E : ∀ x,eval x d*eval x (scale l A.q)=eval x d*eval x (scale r B.q) := by
    intro x
    have ad := eval_identical _ _ A.exact x
    have bd := eval_identical _ _ B.exact x
    rw [scale_eval,product_eval] at ad bd
    rw [scale_eval,scale_eval]
    calc
      _ = l*(eval x d*eval x A.q) := switch _ _ _
      _ = l*(A.stock*eval x p) := congrArg (l*·) ad.symm
      _ = (rd.t*B.stock*A.stock)*(rp.s*eval x p) := grid _ _ _ _
      _ = (rd.t*B.stock*A.stock)*(rp.t*eval x p') := congrArg (_*·) (eval_relation rp x)
      _ = (A.stock*rp.t)*((rd.t*B.stock)*eval x p') := by
        rw [timesComm (rd.t*B.stock) A.stock,grid A.stock]
      _ = (A.stock*rp.t)*(rd.t*(eval x d'*eval x B.q)) := by
        rw [slide (rd.t),bd]
      _ = (A.stock*rp.t)*(rd.s*(eval x d*eval x B.q)) := by
        rw [←slide rd.t,←eval_relation rd x,slide rd.s]
      _ = eval x d*(r*eval x B.q) := by
        change (A.stock*rp.t)*(rd.s*(eval x d*eval x B.q)) =
          eval x d*((rd.s*A.stock*rp.t)*eval x B.q)
        rw [←slide (A.stock*rp.t) rd.s,timesComm (A.stock*rp.t) rd.s,
          ←slide rd.s A.stock,switch (rd.s*A.stock*rp.t) (eval x d)]
  have h := StockScalarProportionality.cancel_product dg E k
  exact (scale_coeff _ _ _).symm.trans (h.trans (scale_coeff _ _ _))

/-- Specialization to two successive raw radical layers. The already
    known relations on both layers suffice; no identical gcd outputs
    or identical receipt stock is required. -/
def adjacent_difference {p p' : List Int} (hp : Live p) (hp' : Live p')
    (L : Rel (Q (next p)) (Q (next p'))) (U : Rel (Q p) (Q p')) :
    Rel (StockNestedDifference.difference p hp) (StockNestedDifference.difference p' hp') :=
  let d := StockDifferenceMeasure.reads p hp
  relate L U (adjacent p hp) (adjacent p' hp') d.divisorExact

#print axioms eval_relation
#print axioms relate
#print axioms adjacent_difference
end CoefficientPole.StockQuotientRestock
