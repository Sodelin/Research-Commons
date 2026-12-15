import MasonTotalLcmMeasures1650
set_option autoImplicit false
namespace CoefficientPole.MasonTotalGcdMeasures
open MasonIntegralGcdTotal (compute associate)
open MasonCompactDomain (rejected_iff_zero)
open StockPolynomialContent (content)
open ListDegree (coefficients)

theorem associate_content (p : List Int) : content (associate p).row=content p := by
  unfold associate
  split
  · rfl
  · split
    · rfl
    · change content (IntegerRowArithmetic.scale (-1) p)=content p
      rw [MasonGaussClose.signed_content]
      exact Nat.one_mul _

private theorem zeroContent {p : List Int} (H : MasonCompactReport.compute p=none) : content p=0 :=
  MasonGaussClose.content_alias (q:=[]) ((rejected_iff_zero p).mp H)

theorem content_exact (p q : List Int) : content (compute p q).row=Nat.gcd (content p) (content q) := by
  unfold compute
  split
  · rename_i H K
    rw [zeroContent H,zeroContent K,Nat.gcd_zero_left]
    rfl
  · rename_i H K
    rw [zeroContent K,Nat.gcd_zero_right]
    exact associate_content p
  · rename_i H K
    rw [zeroContent H,Nat.gcd_zero_left]
    exact associate_content q
  · rename_i H K
    exact (MasonIntegralCanonicalGcd.compute H K).content_exact

theorem conservation (p q : List Int) :
    content (IntegerRowArithmetic.product (compute p q).row (MasonIntegralLcmTotal.compute p q).row) =
      content (IntegerRowArithmetic.product p q) := by
  rw [MasonGaussActual.content_mul,MasonGaussActual.content_mul,content_exact,MasonTotalLcmMeasures.content_exact]
  exact Nat.gcd_mul_lcm _ _

#print axioms associate_content
#print axioms content_exact
#print axioms conservation
end CoefficientPole.MasonTotalGcdMeasures
