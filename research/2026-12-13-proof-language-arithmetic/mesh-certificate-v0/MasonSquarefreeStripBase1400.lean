import MasonDerivativeStrip1350
import MasonStockScale1335
import MasonStockSquarefree1330
set_option autoImplicit false
namespace CoefficientPole.MasonSquarefreeStripBase
open ListDegree (coefficients lastDegree last_exact diffList)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale scale_coeff scale_eval product_eval eval_identifies)
open FinitePolynomialPacking (eval_identical)
open StockSquarefree (Squarefree)
open IntegerPseudoEuclid (combine Live)

theorem constant_divisor_shape (p : List Int) (h : Squarefree p) :
    let g := (combine p (diffList p)).row
    let b := (ActualStockGcd.derivativeCommon p).original
    coefficients g 0≠0 ∧
    ∀ k, coefficients (scale b.stock p) k =
      coefficients (scale (coefficients g 0) b.q) k := by
  let g := (combine p (diffList p)).row
  let b := (ActualStockGcd.derivativeCommon p).original
  have d := (last_exact _ _).mp h
  refine ⟨d.2,?_⟩
  apply eval_identifies
  intro x
  have A := eval_identical _ _ b.exact x
  have gc (k : Nat) : coefficients g k = coefficients [coefficients g 0] k := by
    cases k with
    | zero => rfl
    | succ k => exact d.1 (k+1) (Nat.zero_lt_succ _)
  have ev := eval_identical _ _ gc x
  rw [product_eval,ev] at A
  have S : eval x [coefficients g 0] = coefficients g 0 := by
    change coefficients g 0 + x*0=coefficients g 0
    rw [Int.mul_zero,Int.add_zero]
  rw [S] at A
  exact A.trans (scale_eval _ _ _).symm

theorem squarefree_base_stays_squarefree (p : List Int) (hp : Live p) (hs : Squarefree p) :
    Squarefree (ActualStockGcd.derivativeCommon p).original.q := by
  let b := (ActualStockGcd.derivativeCommon p).original
  let g := (combine p (diffList p)).row
  let Q := StockQuotientDegree.recover b hp
  have hq : Live b.q := ⟨Q.quotient,Q.quotientExact.2⟩
  obtain ⟨gnz,H⟩ := constant_divisor_shape p hs
  have A : ActualStockScale.Scaled b.stock p (scale b.stock p) := scale_coeff _ _
  have B : ActualStockScale.Scaled (coefficients g 0) b.q (scale b.stock p) :=
    fun k => (H k).trans (scale_coeff _ _ _)
  have L := ActualStockScale.gcd_scaled b.live b.live A (ActualStockScale.diff_scaled A) hp
  have R := ActualStockScale.gcd_scaled gnz gnz B (ActualStockScale.diff_scaled B) hq
  exact R.trans (L.symm.trans hs)

#print axioms constant_divisor_shape
#print axioms squarefree_base_stays_squarefree
end CoefficientPole.MasonSquarefreeStripBase
