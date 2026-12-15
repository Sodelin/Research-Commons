import MasonTotalProductLaw1655
import MasonSignedMultiplication1625
set_option autoImplicit false
namespace CoefficientPole.MasonTotalProductAssociate
open MasonTotalProductLaw (G L total_exact)
open MasonIntegralProductLaw (unit unit_signed)
open MasonSignedContentReadout (signed)
open StockPolynomialContent (content content_live)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (product scale scale_coeff)
open PairArithmetic SignedOrderCore

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

theorem unit_product {p q : List Int} (P : Live p) (Q : Live q) :
    unit (product p q)=unit p*unit q := by
  have H : Live (product p q) := MasonIntegralCanonicalGcd.contentImpliesLive
    (fun z=>Nat.mul_ne_zero (content_live P) (content_live Q)
      ((MasonGaussActual.content_mul p q).symm.trans z))
  have n (r : List Int) (R : Live r) : signed r≠0 := by
    intro z
    have h := unit_signed R
    rw [z,Int.mul_zero] at h
    exact (content_live R) (Int.ofNat.inj h.symm)
  apply Int.eq_of_mul_eq_mul_right (IntegerVanishing.product_nonzero (n p P) (n q Q))
  rw [grid (unit p) (unit q) (signed p) (signed q),unit_signed P,unit_signed Q,
    ←MasonSignedMultiplication.signed_mul,unit_signed H,MasonGaussActual.content_mul,Int.ofNat_mul]

theorem associate_coeff (p : List Int) (k : Nat) :
    coefficients (MasonIntegralGcdTotal.associate p).row k=
      coefficients (scale (unit p) p) k := by
  unfold MasonIntegralGcdTotal.associate unit
  cases e : lastDegree p with
  | none =>
    change coefficients p k=coefficients (scale 1 p) k
    rw [scale_coeff,Int.one_mul]
  | some n =>
    dsimp only
    by_cases H : 0<coefficients p n
    · rw [if_pos H,if_pos H]
      rw [scale_coeff,Int.one_mul]
    · rw [if_neg H,if_neg H]

private theorem zeroLeft {p q : List Int} (H : lastDegree p=none) (k : Nat) :
    coefficients (product p q) k=0 := by
  have E := last_spec p
  rw [H] at E
  apply IntegerRowArithmetic.eval_identifies (q:=[])
  intro x
  have f := FinitePolynomialPacking.eval_identical p [] E x
  rw [IntegerRowArithmetic.product_eval,f]
  change 0*IntegerSynthetic.eval x q=0
  exact Int.zero_mul _

private theorem zeroRight {p q : List Int} (H : lastDegree q=none) (k : Nat) :
    coefficients (product p q) k=0 := by
  have E := last_spec q
  rw [H] at E
  apply IntegerRowArithmetic.eval_identifies (q:=[])
  intro x
  have f := FinitePolynomialPacking.eval_identical q [] E x
  rw [IntegerRowArithmetic.product_eval,f]
  change IntegerSynthetic.eval x p*0=0
  exact Int.mul_zero _

/-- The product of the two total algorithms is coefficientwise exactly the
    positive-leading associate of the product, also when either operand is
    a nonempty list of zero coefficients. -/
theorem normalized (p q : List Int) (k : Nat) :
    coefficients (product (G p q) (L p q)) k =
      coefficients (MasonIntegralGcdTotal.associate (product p q)).row k := by
  rw [total_exact,associate_coeff,scale_coeff,scale_coeff]
  cases a : lastDegree p with
  | none => rw [zeroLeft a k,Int.mul_zero,Int.mul_zero]
  | some i =>
    cases b : lastDegree q with
    | none => rw [zeroRight b k,Int.mul_zero,Int.mul_zero]
    | some j =>
      rw [unit_product ⟨i,((last_exact _ _).mp a).2⟩ ⟨j,((last_exact _ _).mp b).2⟩]

#print axioms unit_product
#print axioms associate_coeff
#print axioms normalized
end CoefficientPole.MasonTotalProductAssociate
