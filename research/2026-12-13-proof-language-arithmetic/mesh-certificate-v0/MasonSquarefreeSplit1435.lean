import MasonYunRawSquarefree1430
import MasonYunPowerTransport1430
set_option autoImplicit false
namespace CoefficientPole.MasonSquarefreeSplit
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList last_exact coefficients)
open StockPolynomialPacking (Divides Bezout stock_degree_budget)
open FinitePolynomialPacking (eval_identical)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic
open StockSquarefree (Squarefree clean_guard)

private theorem scalar (x c : Int) : eval x [c]=c := by
  change c+x*0=c
  rw [Int.mul_zero,Int.add_zero]

/-- Any exact stocked split of a squarefree row has coprime parts.
No roster, primality or supplied coprimality between the two parts. -/
def split_coprime {d p : List Int} (B : Divides d p) (S : Squarefree p) :
    Bezout d B.q := by
  let H := IntegerPseudoEuclid.constant_bezout p (diffList p) ((last_exact _ _).mp S)
  let u := plus (product B.q H.u) (product (diffList B.q) H.v)
  let v := product (diffList d) H.v
  refine ⟨B.stock*H.stock,product_nonzero B.live H.live,u,v,?_⟩
  apply eval_identifies
  intro x
  have a := eval_identical _ _ B.exact x
  have e := eval_identical _ _ (ActualStockGcdAlias.diff_alias B.exact) x
  have k := eval_identical (diffList (scale B.stock p)) (scale B.stock (diffList p))
    (fun i=>(ActualStockScale.diff_scaled (scale_coeff _ p) i).trans (scale_coeff _ _ _).symm) x
  rw [scale_eval] at k
  rw [scale_eval,product_eval] at a
  rw [k,PolynomialPowerWronskian.dprod_eval] at e
  have h := eval_identical _ _ H.exact x
  rw [plus_eval,product_eval,product_eval,scalar] at h
  rw [plus_eval,product_eval,product_eval,scalar]
  unfold u v
  rw [plus_eval,product_eval,product_eval,product_eval,
    distribute,←slide (eval x d),←slide (eval x d),←a,
    ←slide (eval x B.q),timesComm (eval x B.q) (eval x (diffList d)),
    asc,←distributeLeft,comm (eval x d*eval x (diffList B.q)) (eval x (diffList d)*eval x B.q)]
  rw [←e,slide,slide,←distribute,h]

theorem split_scan {d p : List Int} (B : Divides d p) (S : Squarefree p) :
    ListDegree.lastDegree (IntegerPseudoEuclid.combine d B.q).row=some 0 :=
  clean_guard (split_coprime B S)

def swapped {d p : List Int} (r : Divides d p) : Divides r.q p :=
  ⟨r.stock,r.live,d,by
    apply eval_identifies
    intro x
    have e := eval_identical _ _ r.exact x
    rw [product_eval] at e ⊢
    rw [timesComm (eval x r.q)]
    exact e⟩

def eval_target {D P Q : List Int} (e : ∀ x,eval x P=eval x Q)
    (L : Divides D P) : Divides D Q :=
  ⟨L.stock,L.live,L.q,by
    apply eval_identifies
    intro x
    have h := eval_identical _ _ L.exact x
    rw [scale_eval,e] at h
    rw [scale_eval]
    exact h⟩

def factor_into_power {R Q : List Int} (S : Squarefree R)
    (hR : IntegerPseudoEuclid.Live R) (m : Nat) (L : Divides R (PolynomialPowerWronskian.power Q m)) :
    Divides R Q := by
  let D := (IntegerPseudoEuclid.combine R Q).row
  let A := (ActualStockGcd.common_receipts R Q).1
  let B := (ActualStockGcd.common_receipts R Q).2
  let AB := StockComputedCofactors.cofactors R Q (.inl hR)
  let CA := RationalLinearBezout.product_left (split_coprime A S) (RationalLinearBezout.swap AB)
  let Bz := StockSquarefree.transport
    (fun x=>by
      have e := eval_identical _ _ B.exact x
      exact e.symm)
    (RationalLinearBezout.swap CA)
  let qStock : Divides Q (scale B.stock Q) :=
    ⟨1,by decide,[B.stock],by
      apply eval_identifies
      intro x
      rw [scale_eval,Int.one_mul,scale_eval,product_eval,scalar,timesComm]⟩
  let BQ := DerivativeQuotient.inheritBezoutClean (StockEuclideanTransfer.self A.q) qStock Bz
  let AP := RationalLinearBezout.swap (RationalLinearBezout.power_left (RationalLinearBezout.swap BQ) m)
  let L' := StockEuclideanTransfer.trans (swapped A) L
  let L'' := eval_target (Q:=product [1] (PolynomialPowerWronskian.power Q m))
    (fun x=>by rw [product_eval,scalar,Int.one_mul]) L'
  let one := MasonYunPowerTransport.strip_right AP L''
  let aq := StockQuotientDegree.recover A hR
  have U := (last_exact [1] 0).mp rfl
  have H := stock_degree_budget one aq.quotientExact U.1
    U.2
  have z := Nat.eq_zero_of_le_zero H
  have d := z ▸ aq.quotientExact
  let a := coefficients A.q 0
  refine ⟨B.stock*a,product_nonzero B.live d.2,scale A.stock B.q,?_⟩
  apply eval_identifies
  intro x
  have ea := eval_identical _ _ A.exact x
  have eb := eval_identical _ _ B.exact x
  rw [scale_eval,product_eval,StockDerivativeStrip.constant_readout d x] at ea
  rw [scale_eval,product_eval] at eb
  rw [scale_eval,product_eval,scale_eval]
  change A.stock*eval x R = eval x D*a at ea
  change B.stock*eval x Q = eval x D*eval x B.q at eb
  calc
    (B.stock*a)*eval x Q = a*(B.stock*eval x Q) := by rw [timesComm B.stock a,slide]
    _ = a*(eval x D*eval x B.q) := congrArg (a*·) eb
    _ = (eval x D*a)*eval x B.q := by rw [←slide,timesComm a (eval x D)]
    _ = eval x R*(A.stock*eval x B.q) := by rw [←ea,timesComm A.stock (eval x R),slide]

#print axioms split_coprime
#print axioms split_scan
#print axioms factor_into_power
end CoefficientPole.MasonSquarefreeSplit
