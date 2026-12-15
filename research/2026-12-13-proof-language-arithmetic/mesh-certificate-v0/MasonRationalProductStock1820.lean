import MasonLiteralRationalLcm1820
set_option autoImplicit false
namespace CoefficientPole.MasonRationalProductStock
open MasonGeneralRationalABC (Row)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open IntegerRowArithmetic (product)
open PairArithmetic SignedOrderCore

def monicGcd {p q : Row} (P : IntegerPseudoEuclid.Live p.num) :
    Row :=
  let G := MasonNormalizedOptimum.canonical (.inl P : IntegerPseudoEuclid.Live p.num ∨ IntegerPseudoEuclid.Live q.num)
  ⟨G.row,coefficients G.row G.index,Int.ne_of_gt G.positive⟩

/-- At arbitrary independent signed denominator stocks, the product of
    actual monic GCD and LCM is converted back to the original rational
    product using the original two leading coefficients over their
    original product denominator. This is the cleared literal equation. -/
theorem literal {p q : Row} {i j : Nat} (P : Degree (coefficients p.num) i) (Q : Degree (coefficients q.num) j) (k : Nat) :
    let G := monicGcd (q:=q) ⟨i,P.2⟩
    let L := MasonLiteralRationalLcm.monic (p:=p) (q:=q) ⟨i,P.2⟩ ⟨j,Q.2⟩
    ((p.den*q.den)*(coefficients p.num i*coefficients q.num j))*coefficients (product G.num L.num) k =
      ((p.den*q.den)*(G.den*L.den))*coefficients (product p.num q.num) k := by
  dsimp only
  simpa only [slide] using congrArg ((p.den*q.den)*·) (MasonRawRationalLcm.product_identity P Q k)

#print axioms literal
end CoefficientPole.MasonRationalProductStock
