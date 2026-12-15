import MasonMinimumReportedFactor1800
set_option autoImplicit false
namespace CoefficientPole.MasonRationalCofactor
open MasonIntegralBoundary (Integral)
open MasonGeneralRationalAlias (RowSame)
open MasonGeneralRationalABC (Row)
open IntegerDegree (Degree)
open ListDegree (coefficients)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product_eval scale scale_eval scale_coeff)
open PairArithmetic SignedOrderCore

/-- A nonzero common divisor fixes its actual integer cofactor uniquely
    up to the EXACT supplied numerator restocking equation. A spelling
    alias on the common factor is fine; a scalar multiple is not. -/
theorem transport {g g' p p' : List Int} {n : Nat}
    (G : Degree (coefficients g) n)
    (alias : ∀ k,coefficients g k=coefficients g' k)
    (A : Integral g p) (B : Integral g' p') (s t : Int)
    (R : ∀ k,s*coefficients p k=t*coefficients p' k) :
    ∀ k,s*coefficients A.q k=t*coefficients B.q k := by
  have E (x : Int) : eval x g*eval x (scale s A.q)=eval x g*eval x (scale t B.q) := by
    have H := FinitePolynomialPacking.eval_identical _ _ A.exact x
    have K := FinitePolynomialPacking.eval_identical _ _ B.exact x
    have L := FinitePolynomialPacking.eval_identical _ _ alias x
    have V := FinitePolynomialPacking.eval_identical (scale s p) (scale t p')
      (fun k=>(scale_coeff _ _ _).trans ((R k).trans (scale_coeff _ _ _).symm)) x
    rw [product_eval] at H K
    rw [scale_eval,scale_eval] at V ⊢
    rw [switch (eval x g) s,switch (eval x g) t,←H,L,←K,V]
  intro k
  exact (scale_coeff _ _ _).symm.trans ((StockScalarProportionality.cancel_product G E k).trans (scale_coeff _ _ _))

/-- The quotient keeps each original denominator. When the common
    factor coefficients agree, the resulting rational quotients agree
    by literal cross-multiplication, even for negative stocks. -/
theorem rational {g g' : List Int} {n : Nat} {p q : Row}
    (G : Degree (coefficients g) n) (alias : ∀ k,coefficients g k=coefficients g' k)
    (R : RowSame p q) (A : Integral g p.num) (B : Integral g' q.num) :
    ∀ k,q.den*coefficients A.q k=p.den*coefficients B.q k :=
  transport G alias A B _ _ R

theorem exact_unique {g p : List Int} {n : Nat}
    (G : Degree (coefficients g) n) (A B : Integral g p) :
    ∀ k,coefficients A.q k=coefficients B.q k := by
  intro k
  have H := transport G (fun _=>rfl) A B 1 1 (fun _=>rfl) k
  rw [Int.one_mul,Int.one_mul] at H
  exact H

#print axioms transport
#print axioms rational
#print axioms exact_unique
end CoefficientPole.MasonRationalCofactor
