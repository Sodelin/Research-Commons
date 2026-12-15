import MasonIntegralProductLaw1650
import MasonIntegralLcmAgreement1650
import MasonIntegralLcmTotal1650
set_option autoImplicit false
namespace CoefficientPole.MasonTotalProductLaw
open ListDegree (coefficients last_spec lastDegree last_exact)
open IntegerRowArithmetic (product product_eval scale scale_eval eval_identifies)
open IntegerSynthetic (eval)
open MasonIntegralProductLaw (unit unit_square)
open MasonCompactReport (Output)
open PairArithmetic SignedOrderCore

abbrev G (p q : List Int) := (MasonIntegralGcdTotal.compute p q).row
abbrev L (p q : List Int) := (MasonIntegralLcmTotal.compute p q).row
abbrev E (p q : List Int) := MasonIntegralLcmTotal.exact p q

theorem euclid_live {p q : List Int} (P : IntegerPseudoEuclid.Live p)
    (Q : IntegerPseudoEuclid.Live q) : L p q=(MasonIntegralLcm.compute P Q).row := by
  unfold L MasonIntegralLcmTotal.compute
  split
  · rename_i H
    obtain ⟨i,nz⟩ := P
    have Z := last_spec p
    rw [H] at Z
    exact False.elim (nz (Z i))
  · split
    · rename_i H
      obtain ⟨i,nz⟩ := Q
      have Z := last_spec q
      rw [H] at Z
      exact False.elim (nz (Z i))
    · rfl

private theorem zeroCoefficients (p q g : List Int)
    (Z : (∀ k,coefficients p k=0) ∨ (∀ k,coefficients q k=0)) :
    ∀ k,coefficients (product g (L p q)) k =
      coefficients (scale (unit p*unit q) (product p q)) k := by
  apply eval_identifies
  intro x
  have e : L p q=[] := MasonIntegralLcmTotal.zero_alias p q Z
  rw [e,product_eval,scale_eval,product_eval]
  change eval x g*0 = (unit p*unit q)*(eval x p*eval x q)
  rw [Int.mul_zero]
  cases Z with
  | inl H =>
    have z := FinitePolynomialPacking.eval_identical p [] H x
    change eval x p=0 at z
    rw [z,Int.zero_mul,Int.mul_zero]
  | inr H =>
    have z := FinitePolynomialPacking.eval_identical q [] H x
    change eval x q=0 at z
    rw [z,Int.mul_zero,Int.mul_zero]

private theorem liveCoefficients {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    ∀ k,coefficients (product (MasonIntegralCanonicalGcd.compute P Q).row (L p q)) k =
      coefficients (scale (unit p*unit q) (product p q)) k := by
  have e : ∀ k,coefficients (MasonIntegralCanonicalLcm.candidate P Q).row k=coefficients (L p q) k := by
    intro k
    rw [euclid_live (MasonCompactDomain.source_live P) (MasonCompactDomain.source_live Q)]
    exact MasonIntegralLcmAgreement.euclidean P Q k
  apply eval_identifies
  intro x
  have F := FinitePolynomialPacking.eval_identical _ _ (MasonIntegralProductLaw.exact P Q) x
  rw [product_eval] at F
  rw [product_eval,←FinitePolynomialPacking.eval_identical _ _ e x]
  exact F

/-- Actual total GCD and actual total Euclidean LCM multiply to the original
    integer polynomial product with its leading sign normalized. The unit
    is computed separately from the two input rows; no live premise. -/
theorem total_exact (p q : List Int) :
    ∀ k,coefficients (product (G p q) (L p q)) k =
      coefficients (scale (unit p*unit q) (product p q)) k := by
  intro k
  unfold G MasonIntegralGcdTotal.compute
  split
  · rename_i H K
    exact zeroCoefficients p q _ (.inl ((MasonCompactDomain.rejected_iff_zero p).mp H)) k
  · rename_i H K
    exact zeroCoefficients p q _ (.inr ((MasonCompactDomain.rejected_iff_zero q).mp K)) k
  · rename_i H K
    exact zeroCoefficients p q _ (.inl ((MasonCompactDomain.rejected_iff_zero p).mp H)) k
  · rename_i P Q
    exact liveCoefficients P Q k

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

theorem total_restore (p q : List Int) :
    ∀ k,coefficients (scale (unit p*unit q) (product (G p q) (L p q))) k =
      coefficients (product p q) k := by
  apply eval_identifies
  intro x
  have H := FinitePolynomialPacking.eval_identical _ _ (total_exact p q) x
  rw [scale_eval,H,scale_eval,←slide,grid (unit p) (unit q) (unit p) (unit q),
    unit_square,unit_square,Int.one_mul,Int.one_mul]

#print axioms euclid_live
#print axioms total_exact
#print axioms total_restore
end CoefficientPole.MasonTotalProductLaw
