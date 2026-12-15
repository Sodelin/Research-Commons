import MasonEuclideanOptimum1815
import MasonIntegralLcmAgreement1650
import MasonSumMismatch1750
set_option autoImplicit false
namespace CoefficientPole.MasonNormalizedOptimum
open MasonEuclideanOptimum (gcd Optimum)
open IntegerPseudoEuclid (Live combine_live)
open MasonGaussSigned (PosLead)
open StockPolynomialContent (content)
open ListDegree (coefficients last_exact)
open MasonStripScale (flip move)
open MasonStripRunScale (trans)
open MasonActualLayers (moveDivisor)
open MasonCertificateCheck (sameRows sameRows_exact)

def canonical {p q : List Int} (L : Live p ∨ Live q) : MasonNormalizedBasis.CanonicalRow (gcd p q) :=
  MasonNormalizedBasis.canonicalRow _ (combine_live p q L)

def canonicalOpt {p q : List Int} (L : Live p ∨ Live q) : Optimum (canonical L).row p q :=
  let R := ActualStockGcd.common_receipts p q
  let N := canonical L
  ⟨moveDivisor N.related R.1,moveDivisor N.related R.2,⟨N.index,N.degree.2⟩,
    fun A B=>move N.related (ActualStockGcd.greatest_receipt A B),flip N.related⟩

structure Normal (g p q : List Int) where
  optimal : Optimum g p q
  positive : PosLead g
  primitive : content g=1

theorem unique {g p q : List Int} (N : Normal g p q) (L : Live p ∨ Live q) :
    ∀ k,coefficients g k=coefficients (canonical L).row k :=
  let C := canonical L
  MasonIntegralLcmAgreement.coefficient_unique N.positive ⟨C.index,C.degree,C.positive⟩
    (N.primitive.trans C.primitiveContent.symm) (trans N.optimal.alignment C.related)

def test {p q : List Int} (L : Live p ∨ Live q) (g : List Int) : Bool :=
  sameRows g (canonical L).row

def receipt {g p q : List Int} (L : Live p ∨ Live q) (H : test L g=true) : Normal g p q := by
  let C := canonical L
  let K := canonicalOpt L
  have E := (sameRows_exact _ _).mp H
  let R := MasonCompactRecode.coefficientsAlias E
  have N := (ActualStockGcdAlias.scan_alias E).trans ((last_exact _ _).mpr C.degree)
  let D := (last_exact _ _).mp N
  refine ⟨⟨moveDivisor (flip R) K.left,moveDivisor (flip R) K.right,⟨C.index,D.2⟩,
    fun U V=>move (flip R) (K.optimal U V),trans R K.alignment⟩,
    ⟨C.index,D,(E _).symm ▸ C.positive⟩,(MasonGaussClose.content_alias E).trans C.primitiveContent⟩

theorem exact {g p q : List Int} (L : Live p ∨ Live q) :
    test L g=true ↔ Nonempty (Normal g p q) :=
  ⟨fun H=>⟨receipt L H⟩,fun ⟨H⟩=>(sameRows_exact _ _).mpr (unique H L)⟩

/-- Arbitrary candidate rejection pinpoints the first coefficient differing
    from the positive primitive Euclidean optimum. This does NOT reject
    its potential unnormalized stocked optimality. -/
def firstFailure {g p q : List Int} (L : Live p ∨ Live q) (H : test L g=false) :
    MasonSumMismatch.First g (canonical L).row :=
  MasonSumMismatch.first _ _ H

#print axioms canonicalOpt
#print axioms unique
#print axioms receipt
#print axioms exact
#print axioms firstFailure
end CoefficientPole.MasonNormalizedOptimum
