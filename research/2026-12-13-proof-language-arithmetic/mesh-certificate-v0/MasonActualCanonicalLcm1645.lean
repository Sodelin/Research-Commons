import MasonCanonicalLcm1640
import MasonStockLcmTotal1640
set_option autoImplicit false
namespace CoefficientPole.MasonActualCanonicalLcm
open StockSparseBasis (taggedProduct)
open StockPolynomialPacking (Divides)
open MasonCompactReport (Output compute)
open MasonContentDivisibilities (actualGoods actualRows)
open MasonBilateralActual (inputRel)
open MasonActualMergeAdapter (packet)
open MasonActualLayers (moveDivisor)
open MasonStripScale (Rel flip move)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale_coeff)
open IntegerPseudoEuclid (Live)

abbrev meet {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) := taggedProduct (actualRows P Q).meetRows

abbrev join {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) := taggedProduct (actualRows P Q).joinRows

def left {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) : Divides p (join P Q) :=
  moveDivisor (flip (inputRel (packet P)))
    (MasonCanonicalMeetJoinDivides.witnesses _ _ (actualGoods P) (actualGoods Q) A.pairwise B.pairwise).2.2.1

def right {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) : Divides q (join P Q) :=
  moveDivisor (flip (inputRel (packet Q)))
    (MasonCanonicalMeetJoinDivides.witnesses _ _ (actualGoods P) (actualGoods Q) A.pairwise B.pairwise).2.2.2
  
def least {p q m : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B)
    (U : Divides p m) (V : Divides q m) : Divides (join P Q) m :=
  let M := (MasonContentDivisibilities.product_content P Q).meetLeft
  let G := StockQuotientDegree.recover M (MasonCompactDomain.source_live P)
  let S := MasonCanonicalGcd.shares _ _ (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  MasonCanonicalLcm.least_from_shares S G.divisorExact
    (moveDivisor (inputRel (packet P)) U) (moveDivisor (inputRel (packet Q)) V)

theorem exact_iff {p q m : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) :
    Nonempty (Divides (join P Q) m) ↔ Nonempty (Divides p m) ∧ Nonempty (Divides q m) :=
  ⟨fun ⟨H⟩=>⟨⟨StockEuclideanTransfer.trans (left P Q) H⟩,
    ⟨StockEuclideanTransfer.trans (right P Q) H⟩⟩,
    fun ⟨⟨U⟩,⟨V⟩⟩=>⟨least P Q U V⟩⟩

def sameStock {p q : List Int} (U : Divides p q) (V : Divides q p)
    (Al : Live p) (Bl : Live q) : Rel p q := by
  let A := StockQuotientDegree.recover U Bl
  let B := StockQuotientDegree.recover V Al
  have eqDegree {r : List Int} {i j : Nat} (I : IntegerDegree.Degree (coefficients r) i)
      (J : IntegerDegree.Degree (coefficients r) j) : i=j :=
    Option.some.inj (((ListDegree.last_exact _ _).mpr I).symm.trans ((ListDegree.last_exact _ _).mpr J))
  have lt (a b : Nat) : a ≤ a+b := Nat.le_add_right _ _
  have e : A.source=A.divisor := Nat.le_antisymm
    (calc
      A.source = B.divisor := eqDegree A.sourceExact B.divisorExact
      _ ≤ B.divisor+B.quotient := lt _ _
      _ = B.source := B.split.symm
      _ = A.divisor := eqDegree B.sourceExact A.divisorExact)
    (calc
      A.divisor ≤ A.divisor+A.quotient := lt _ _
      _ = A.source := A.split.symm)
  have S := StockScalarProportionality.same_degree_scalar U A.divisorExact (e ▸ A.sourceExact)
  have M : ∀ k, coefficients (IntegerRowArithmetic.scale U.stock q) k =
      coefficients (IntegerRowArithmetic.scale (coefficients U.q 0) p) k :=
    IntegerRowArithmetic.eval_identifies _ _ (fun x=>by
      rw [IntegerRowArithmetic.scale_eval,IntegerRowArithmetic.scale_eval]
      exact S.2 x)
  exact ⟨coefficients U.q 0,U.stock,S.1,U.live,fun k=>
    (scale_coeff _ _ _).symm.trans ((M k).symm.trans (scale_coeff _ _ _))⟩

private theorem liveMove {p q : List Int} (R : Rel p q) (P : Live p) : Live q := by
  obtain ⟨i,nz⟩ := P
  exact ⟨i,fun z=>IntegerVanishing.product_nonzero R.ns nz ((R.eq i).trans
    ((congrArg (fun x=>R.t*x) z).trans (Int.mul_zero _)))⟩

theorem join_live {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) : Live (join P Q) := by
  let a := liveMove (inputRel (packet P)) (MasonCompactDomain.source_live P)
  let b := liveMove (inputRel (packet Q)) (MasonCompactDomain.source_live Q)
  have H := MasonGaussClose.live_product a b
  have R := MasonCompactRecode.coefficientsAlias (actualRows P Q).exactProduct
  have H' := liveMove (flip R) H
  let d : Divides (join P Q) (IntegerRowArithmetic.product (meet P Q) (join P Q)) :=
    ⟨1,by decide,meet P Q,fun k=> by
      rw [scale_coeff,Int.one_mul,IntegerRowArithmetic.product_coeff,IntegerRowArithmetic.product_coeff]
      exact IntegerConvolution.commutative _ _ _⟩
  let z := StockQuotientDegree.recover d H'
  exact ⟨_,z.divisorExact.2⟩

theorem raw_live {p q : List Int} (P : Live p) (Q : Live q) :
    Live (MasonStockLcm.computedRow p q) := by
  let T := ActualStockGcd.common_receipts p q
  let a := StockQuotientDegree.recover T.1 P
  let b := StockQuotientDegree.recover T.2 Q
  have H := FinitePolynomialPacking.product_degree a.divisorExact
    (FinitePolynomialPacking.product_degree a.quotientExact b.quotientExact)
  exact ⟨_,H.2⟩

/-- The two separately computed candidates can have different stocks.
    They nevertheless agree up to a nonzero scalar, deduced from universal
    leastness rather than a shared-factor naming or division convention. -/
def euclidean {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) : Rel (join P Q) (MasonStockLcm.computedRow p q) :=
  sameStock
    (least P Q (MasonStockLcm.computed_left p q) (MasonStockLcm.computed_right p q))
    (MasonStockLcm.computed_least_all (left P Q) (right P Q))
    (join_live P Q) (raw_live (MasonCompactDomain.source_live P) (MasonCompactDomain.source_live Q))

#print axioms join_live
#print axioms raw_live
#print axioms euclidean
#print axioms left
#print axioms right
#print axioms least
#print axioms exact_iff
#print axioms sameStock
end CoefficientPole.MasonActualCanonicalLcm
