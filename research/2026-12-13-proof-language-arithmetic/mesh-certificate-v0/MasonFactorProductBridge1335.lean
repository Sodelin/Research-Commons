import MasonStockSquarefree1330
import MasonStockLinearClosure1330
set_option autoImplicit false
namespace CoefficientPole.MasonFactorProductBridge
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList coefficients)
open IntegerDegree (Degree)
open StockPolynomialPacking (Bezout)
open RationalLinearBezout (swap product_left)
open StockSquarefree (absorb transport)
open SignedOrderCore PairArithmetic

def merged (a b u v : List Int) := plus (product u b) (product a v)

def cofactor_witness {a b u v : List Int}
    (L : Bezout a u) (R : Bezout b v) (C : Bezout a b) :
    Bezout (product a b) (merged a b u v) :=
  let l := absorb v (swap (product_left (swap L) (swap C)))
  let r := absorb u (swap (product_left (swap R) C))
  product_left l (transport (fun x=>by
    rw [merged,plus_eval,plus_eval,product_eval,product_eval,product_eval,product_eval,
      timesComm (eval x v) (eval x a), timesComm (eval x b) (eval x u),comm]) r)

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

theorem product_source {p q g h a b : List Int}
    (P : ∀ x,eval x p=eval x g*eval x a)
    (Q : ∀ x,eval x q=eval x h*eval x b) (x : Int) :
    eval x (product p q)=eval x (product g h)*eval x (product a b) := by
  rw [product_eval,product_eval,product_eval,P x,Q x,grid]

theorem product_derived {p q g h a b u v : List Int}
    (P : ∀ x,eval x p=eval x g*eval x a)
    (Q : ∀ x,eval x q=eval x h*eval x b)
    (D : ∀ x,eval x (diffList p)=eval x g*eval x u)
    (E : ∀ x,eval x (diffList q)=eval x h*eval x v) (x : Int) :
    eval x (diffList (product p q)) =
      eval x (product g h)*eval x (merged a b u v) := by
  rw [PolynomialPowerWronskian.dprod_eval,product_eval,merged,plus_eval,
    product_eval,product_eval,P x,Q x,D x,E x,distribute,
     grid (eval x g) (eval x u) (eval x h) (eval x b),
     grid (eval x g) (eval x a) (eval x h) (eval x v)]

/-- Locally split the two inputs and their derivatives. The two derivative-flanked
    common factors multiply to a greatest stock divisor of the product and its derivative. -/
theorem product_computed_common_degree {p q g h a b u v : List Int} {i j k : Nat}
    (P : ∀ x,eval x p=eval x g*eval x a)
    (Q : ∀ x,eval x q=eval x h*eval x b)
    (D : ∀ x,eval x (diffList p)=eval x g*eval x u)
    (E : ∀ x,eval x (diffList q)=eval x h*eval x v)
    (L : Bezout a u) (R : Bezout b v) (C : Bezout a b)
    (dg : Degree (coefficients g) i) (dh : Degree (coefficients h) j)
    (dc : Degree (coefficients (IntegerPseudoEuclid.combine (product p q) (diffList (product p q))).row) k) :
    i+j=k :=
  StockLinearClosure.computed_degree_from_common (product_source P Q) (product_derived P Q D E)
    (cofactor_witness L R C) (FinitePolynomialPacking.product_degree dg dh) dc

private theorem cancel (a b c : Nat) (h : a+b = a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem product_reduced_degree {p q g h a b u v : List Int} {i j m n : Nat}
    (P : ∀ x,eval x p=eval x g*eval x a)
    (Q : ∀ x,eval x q=eval x h*eval x b)
    (D : ∀ x,eval x (diffList p)=eval x g*eval x u)
    (E : ∀ x,eval x (diffList q)=eval x h*eval x v)
    (L : Bezout a u) (R : Bezout b v) (C : Bezout a b)
    (dg : Degree (coefficients g) i) (dh : Degree (coefficients h) j)
    (da : Degree (coefficients a) m) (db : Degree (coefficients b) n) :
    Degree (coefficients (ActualStockGcd.derivativeCommon (product p q)).original.q) (m+n) := by
  have ev (x : Int) : eval x (product p q)=eval x (product (product g h) (product a b)) := by
    rw [product_eval x (product g h)]
    exact product_source P Q x
  have ec := eval_identifies (p:=product p q) (q:=product (product g h) (product a b)) ev
  have prod := FinitePolynomialPacking.product_degree (FinitePolynomialPacking.product_degree dg dh)
    (FinitePolynomialPacking.product_degree da db)
  have ef : Degree (coefficients (product p q)) ((i+j)+(m+n)) :=
    ⟨fun d hd=>(ec d).trans (prod.1 d hd),fun e=>prod.2 ((ec _).symm.trans e)⟩
  let S := StockQuotientDegree.derivativeDegrees (product p q) ⟨_,ef.2⟩
  have ge := product_computed_common_degree P Q D E L R C dg dh S.divisorExact
  have gd := ge.symm ▸ S.divisorExact
  have split := DerivativeQuotient.degree_split
    (ActualStockGcd.derivativeCommon (product p q)).original ef gd S.quotientExact
  have reduced : m+n = S.quotient := cancel (i+j) (m+n) S.quotient split
  exact reduced.symm ▸ S.quotientExact

#print axioms product_reduced_degree
#print axioms cofactor_witness
#print axioms product_source
#print axioms product_derived
#print axioms product_computed_common_degree
end CoefficientPole.MasonFactorProductBridge
