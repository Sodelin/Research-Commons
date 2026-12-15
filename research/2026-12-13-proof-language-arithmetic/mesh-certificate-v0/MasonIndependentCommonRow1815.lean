import MasonNormalizedOptimum1815
import MasonCommonFactorAlias1755
set_option autoImplicit false
namespace CoefficientPole.MasonIndependentCommonRow
open MasonNormalizedOptimum (canonical canonicalOpt)
open MasonActualCanonicalLcm (meet sameStock)
open MasonCompactReport (Output compute)
open MasonStripScale (Rel flip move)
open MasonStripRunScale (trans)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)

theorem sparse_equals_raw {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) (L : Live p ∨ Live q) (k : Nat) :
    coefficients (meet P Q) k=coefficients (canonical L).row k :=
  let C := canonical L
  MasonIntegralLcmAgreement.coefficient_unique (MasonCommonFactorAlias.positiveMeet P Q)
    ⟨C.index,C.degree,C.positive⟩
    ((MasonIntegralCanonicalGcd.meetPrimitive P Q).trans C.primitiveContent.symm)
    (trans (MasonSparseUnitGuard.meetStock P Q) C.related) k

theorem factor_free_restock {p q p' q' : List Int} (R : Rel p p') (S : Rel q q')
    (L : Live p ∨ Live q) (K : Live p' ∨ Live q') (k : Nat) :
    coefficients (canonical L).row k=coefficients (canonical K).row k := by
  let A := canonical L
  let B := canonical K
  let C := canonicalOpt L
  let D := canonicalOpt K
  have r := sameStock
    (D.optimal (move R C.left) (move S C.right))
    (C.optimal (move (flip R) D.left) (move (flip S) D.right)) C.live D.live
  exact MasonIntegralLcmAgreement.coefficient_unique ⟨A.index,A.degree,A.positive⟩ ⟨B.index,B.degree,B.positive⟩
    (A.primitiveContent.trans B.primitiveContent.symm) r k

#print axioms sparse_equals_raw
#print axioms factor_free_restock
end CoefficientPole.MasonIndependentCommonRow
