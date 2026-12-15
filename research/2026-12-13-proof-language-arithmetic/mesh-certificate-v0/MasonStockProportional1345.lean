import MasonPowerInventory1340
import MasonInventoryReadout1340
set_option autoImplicit false
namespace CoefficientPole.StockScalarProportionality
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (coefficients lastDegree last_exact last_spec diffList)
open IntegerDegree (Degree)
open StockPolynomialPacking (Divides)
open FinitePolynomialPacking (eval_identical product_degree)
open PolynomialPowerWronskian (minusRow)
open StockPowerInventory (Evidence Roster)
open IntegerPseudoEuclid (combine Live)
open PairArithmetic SignedOrderCore

private theorem scalar (x z : Int) : eval x [z]=z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

private theorem minusEval (x : Int) (a b : List Int) :
    eval x (minusRow a b) = eval x a + -(eval x b) := by
  rw [minusRow,plus_eval,scale_eval,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul]

theorem cancel_product {g a b : List Int} {i : Nat} (G : Degree (coefficients g) i)
    (eq : ∀ x,eval x g*eval x a=eval x g*eval x b) :
    ∀ k,coefficients a k=coefficients b k := by
  let r := minusRow a b
  have z : ∀ k, coefficients r k=0 := by
    cases d : lastDegree r with
    | none =>
      have Z := last_spec r
      rw [d] at Z
      exact Z
    | some j =>
      have D := product_degree G ((last_exact r j).mp d)
      have v (x : Int) : eval x (product g r)=eval x [] := by
        change eval x (product g (minusRow a b))=0
        rw [product_eval,minusEval,distribute,timesNeg,eq x,inverse]
      exact False.elim (D.2 (eval_identifies _ _ v _))
  intro k
  have M := z k
  change coefficients (minusRow a b) k=0 at M
  rw [minusRow,plus_coeff,scale_coeff,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul] at M
  calc
    _ = (coefficients a k + -(coefficients b k))+coefficients b k := by
      rw [asc,comm (-(coefficients b k)),inverse,Int.add_zero]
    _ = _ := by rw [M,comm 0,Int.add_zero]

/-- A stock-divisibility receipt between equal-degree rows gives a scalar
    relation with both integer scalars nonzero, no normalization chosen. -/
theorem same_degree_scalar {g G : List Int} {i : Nat}
    (d : Divides g G) (gd : Degree (coefficients g) i) (GD : Degree (coefficients G) i) :
    (coefficients d.q 0)≠0 ∧
      (∀ x, d.stock*eval x G=(coefficients d.q 0)*eval x g) := by
  have E := (StockQuotientDegree.quotient_exact d GD gd).2
  rw [Nat.sub_self] at E
  refine ⟨E.2,fun x=>?_⟩
  have e := eval_identical _ _ d.exact x
  rw [scale_eval,product_eval] at e
  have Z (k : Nat) : coefficients d.q k=coefficients [coefficients d.q 0] k := by
    cases k with
    | zero => rfl
    | succ k => exact E.1 _ (Nat.zero_lt_succ _)
  rw [eval_identical _ _ Z x,scalar,timesComm (eval x g)] at e
  exact e

structure CommonShape (p g r : List Int) where
  s : Int
  t : Int
  liveS : s≠0
  liveT : t≠0
  gcd : ∀ x, s*eval x (combine p (diffList p)).row=t*eval x g
  cofactor : ∀ k, coefficients (scale
      (s*(ActualStockGcd.derivativeCommon p).original.stock) r) k =
    coefficients (scale t (ActualStockGcd.derivativeCommon p).original.q) k

def identify {p g r h : List Int} {i : Nat} (P : Live p) (gd : Degree (coefficients g) i)
    (E : Evidence p g r h) : CommonShape p g r := by
  let obs := ActualStockGcd.derivativeCommon p
  let D := StockQuotientDegree.derivativeDegrees p P
  have q := StockLinearClosure.computed_degree_from_common E.original E.derivative E.coprime gd D.divisorExact
  have gp : Divides g p := ⟨1,by decide,r,eval_identifies _ _ (fun x=>by
    rw [scale_eval,Int.one_mul,product_eval,E.original x])⟩
  have gq : Divides g (diffList p) := ⟨1,by decide,h,eval_identifies _ _ (fun x=>by
    rw [scale_eval,Int.one_mul,product_eval,E.derivative x])⟩
  let d := ActualStockGcd.greatest_receipt gp gq
  have align := same_degree_scalar d gd (q.symm ▸ D.divisorExact)
  refine ⟨d.stock,coefficients d.q 0,d.live,align.1,align.2,?_⟩
  apply cancel_product gd
  intro x
  have ex := eval_identical _ _ obs.original.exact x
  rw [scale_eval,product_eval] at ex
  rw [scale_eval,scale_eval]
  change eval x g*((d.stock*obs.original.stock)*eval x r)=
    eval x g*(coefficients d.q 0*eval x obs.original.q)
  rw [slide d.stock obs.original.stock,switch (eval x g) d.stock,
    switch (eval x g) obs.original.stock,←E.original x,ex,←slide d.stock,
    align.2 x,slide (coefficients d.q 0),switch (coefficients d.q 0) (eval x g)]

#print axioms cancel_product
#print axioms same_degree_scalar
#print axioms identify
end CoefficientPole.StockScalarProportionality

