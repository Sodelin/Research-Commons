import MasonRationalRejectCategory1755
import MasonIntegralLcmAgreement1650
set_option autoImplicit false
namespace CoefficientPole.MasonCommonFactorAlias
open MasonCompactReport (Output compute)
open MasonStripScale (Rel move flip)
open MasonActualCanonicalLcm (meet sameStock)
open MasonContentDivisibilities (actualRows actualGoods product_content)
open MasonIntegralCanonicalGcd (meetPrimitive contentImpliesLive)
open MasonGaussSigned (PosLead)
open MasonOuterOverlap (compile)
open MasonOuterWeights (entries rows_exact fromEntries)
open MasonOverlapMeetJoin (pairs)
open ListDegree (coefficients)
open IntegerPseudoEuclid (Live)

def positiveMeet {p q : List Int} {P : Output p} {Q : Output q} (H : compute p=some P) (K : compute q=some Q) :
    PosLead (meet H K) :=
  let T := compile (actualGoods H) (actualGoods K) P.pairwise Q.pairwise
  let U := MasonOverlapMeetJoin.meet (pairs T.trace (fromEntries P.entries) (fromEntries Q.entries))
  let A := MasonOverlapCanonical.packet (entries U) ((rows_exact U).symm ▸ T.good) ((rows_exact U).symm ▸ T.separated)
  MasonIntegralCanonicalLcm.taggedLead _ A.positivePrimitive

def meetRel {p q p' q' : List Int} {P : Output p} {Q : Output q} {P' : Output p'} {Q' : Output q'}
    (U : Rel p p') (V : Rel q q') (A : compute p=some P) (B : compute q=some Q)
    (C : compute p'=some P') (D : compute q'=some Q') :
    Rel (meet A B) (meet C D) := by
  let H := product_content A B
  let K := product_content C D
  let X := positiveMeet A B
  let Y := positiveMeet C D
  exact sameStock
    (MasonCanonicalGcd.actual_greatest C D (move U H.meetLeft) (move V H.meetRight))
    (MasonCanonicalGcd.actual_greatest A B (move (flip U) K.meetLeft) (move (flip V) K.meetRight))
    ⟨X.n,X.deg.2⟩ ⟨Y.n,Y.deg.2⟩

theorem canonical_coeff {p q p' q' : List Int} {P : Output p} {Q : Output q} {P' : Output p'} {Q' : Output q'}
    (U : Rel p p') (V : Rel q q') (A : compute p=some P) (B : compute q=some Q)
    (C : compute p'=some P') (D : compute q'=some Q') (k : Nat) :
    coefficients (meet A B) k=coefficients (meet C D) k :=
  MasonIntegralLcmAgreement.coefficient_unique (positiveMeet A B) (positiveMeet C D)
    ((meetPrimitive A B).trans (meetPrimitive C D).symm) (meetRel U V A B C D) k

/-- Selected nonconstant common-factor certificates have identical
    canonical factor coefficients under independent restocking. The
    two integer quotients may change with the literal numerators. -/
theorem negative_coeff {p q p' q' : List Int}
    (U : Rel p p') (V : Rel q q') (P : Live p) (Q : Live q) (P' : Live p') (Q' : Live q')
    (E : MasonSparseUnitGuard.test p q=false) (F : MasonSparseUnitGuard.test p' q'=false) (k : Nat) :
    coefficients (MasonSparseRejectWitness.produce P Q E).row k =
      coefficients (MasonSparseRejectWitness.produce P' Q' F).row k :=
  canonical_coeff U V (MasonCompactDomain.verified P).2 (MasonCompactDomain.verified Q).2
    (MasonCompactDomain.verified P').2 (MasonCompactDomain.verified Q').2 k

theorem rational_factor {T U : MasonGeneralRationalABC.Triple} (S : MasonGeneralRationalAlias.Same T U)
    (P : Live T.a.num) (Q : Live T.b.num) (P' : Live U.a.num) (Q' : Live U.b.num)
    (E : MasonSparseUnitGuard.test T.a.num T.b.num=false)
    (F : MasonSparseUnitGuard.test U.a.num U.b.num=false) (k : Nat) :
    coefficients (MasonSparseRejectWitness.produce P Q E).row k =
      coefficients (MasonSparseRejectWitness.produce P' Q' F).row k :=
  negative_coeff (MasonRationalRejectCategory.numeratorRel S.a)
    (MasonRationalRejectCategory.numeratorRel S.b) P Q P' Q' E F k

#print axioms positiveMeet
#print axioms canonical_coeff
#print axioms rational_factor
end CoefficientPole.MasonCommonFactorAlias
