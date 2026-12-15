import MasonNormalizedOptimum1815
set_option autoImplicit false
namespace CoefficientPole.MasonRawRationalLcm
open IntegerPseudoEuclid (Live combine)
open StockPolynomialPacking (Divides)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product product_eval product_coeff scale scale_eval scale_coeff eval_identifies)
open MasonStripScale (Rel flip move same_degree)
open MasonActualLayers (moveDivisor)
open MasonStripRunScale (trans)
open MasonNormalizedOptimum (canonical)
open MasonStockLcm (computedRow computed_left computed_right computed_least_all)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic

/-- Actual rational polynomial LCM representative: raw Euclidean
    gcd/cofactors and integer content/lead normalization only.
    No factor list is generated or supplied. -/
def normal {p q : List Int} (P : Live p) (Q : Live q) :=
  MasonNormalizedBasis.canonicalRow (computedRow p q) (MasonActualCanonicalLcm.raw_live P Q)

def upperLeft {p q : List Int} (P : Live p) (Q : Live q) : Divides p (normal P Q).row :=
  move (normal P Q).related (computed_left p q)

def upperRight {p q : List Int} (P : Live p) (Q : Live q) : Divides q (normal P Q).row :=
  move (normal P Q).related (computed_right p q)

def least {p q m : List Int} (P : Live p) (Q : Live q)
    (A : Divides p m) (B : Divides q m) : Divides (normal P Q).row m :=
  moveDivisor (normal P Q).related (computed_least_all A B)

theorem exact {p q m : List Int} (P : Live p) (Q : Live q) :
    Nonempty (Divides (normal P Q).row m) ↔ Nonempty (Divides p m) ∧ Nonempty (Divides q m) :=
  ⟨fun ⟨D⟩=>⟨⟨StockEuclideanTransfer.trans (upperLeft P Q) D⟩,
    ⟨StockEuclideanTransfer.trans (upperRight P Q) D⟩⟩,
    fun ⟨⟨A⟩,⟨B⟩⟩=>⟨least P Q A B⟩⟩

theorem restock {p q p' q' : List Int} (R : Rel p p') (S : Rel q q')
    (P : Live p) (Q : Live q) (P' : Live p') (Q' : Live q') (k : Nat) :
    coefficients (normal P Q).row k=coefficients (normal P' Q').row k := by
  let A := normal P Q
  let B := normal P' Q'
  have W := MasonActualCanonicalLcm.sameStock
    (least P Q (moveDivisor (flip R) (upperLeft P' Q')) (moveDivisor (flip S) (upperRight P' Q')))
    (least P' Q' (moveDivisor R (upperLeft P Q)) (moveDivisor S (upperRight P Q)))
    ⟨A.index,A.degree.2⟩ ⟨B.index,B.degree.2⟩
  exact MasonIntegralLcmAgreement.coefficient_unique ⟨A.index,A.degree,A.positive⟩
    ⟨B.index,B.degree,B.positive⟩ (A.primitiveContent.trans B.primitiveContent.symm) W k

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem to_eval {p q : List Int} (E : Rel p q) (x : Int) :
    E.s*eval x p=E.t*eval x q := by
  have H := FinitePolynomialPacking.eval_identical (scale E.s p) (scale E.t q)
    (fun k=>(scale_coeff _ _ _).trans ((E.eq k).trans (scale_coeff _ _ _).symm)) x
  rw [scale_eval,scale_eval] at H
  exact H

private theorem to_coeff {p q : List Int} (a b : Int)
    (E : ∀ x,a*eval x p=b*eval x q) (k : Nat) :
    a*coefficients p k=b*coefficients q k :=
  (scale_coeff _ _ _).symm.trans ((eval_identifies (scale a p) (scale b q)
    (fun x=>by rw [scale_eval,scale_eval,E]) k).trans (scale_coeff _ _ _))

def productRel {a b c d : List Int} (L : Rel a b) (R : Rel c d) : Rel (product a c) (product b d) :=
  ⟨L.s*R.s,L.t*R.t,product_nonzero L.ns R.ns,product_nonzero L.nt R.nt,
    to_coeff _ _ (fun x=>by
      rw [product_eval,product_eval,grid L.s R.s,grid L.t R.t,to_eval L,to_eval R])⟩

def rawProduct (p q : List Int) :
    Rel (product (combine p q).row (computedRow p q)) (product p q) := by
  let D := ActualStockGcd.common_receipts p q
  let g := (combine p q).row
  refine ⟨1,D.1.stock*D.2.stock,by decide,product_nonzero D.1.live D.2.live,to_coeff _ _ ?_⟩
  intro x
  have L := FinitePolynomialPacking.eval_identical _ _ D.1.exact x
  have R := FinitePolynomialPacking.eval_identical _ _ D.2.exact x
  rw [scale_eval,product_eval] at L R
  change 1*eval x (product g (product g (product D.1.q D.2.q))) =
    (D.1.stock*D.2.stock)*eval x (product p q)
  rw [Int.one_mul,product_eval,product_eval,product_eval,product_eval,grid D.1.stock D.2.stock,L,R,
    grid (eval x g) (eval x D.1.q) (eval x g) (eval x D.2.q),slide]

abbrev common {p q : List Int} (P : Live p) (Q : Live q) := (canonical (.inl P : Live p ∨ Live q)).row
abbrev multiple {p q : List Int} (P : Live p) (Q : Live q) := (normal P Q).row

def productShape {p q : List Int} (P : Live p) (Q : Live q) :
    Rel (product (common P Q) (multiple P Q)) (product p q) :=
  trans (flip (productRel (canonical (.inl P : Live p ∨ Live q)).related (normal P Q).related))
    (rawProduct p q)

/-- Exact coefficient equality after making each nonzero polynomial
    monic over its own (possibly negative) leading-coefficient stock. -/
theorem monicCross {p q : List Int} {i j : Nat} (R : Rel p q)
    (P : Degree (coefficients p) i) (Q : Degree (coefficients q) j) (k : Nat) :
    coefficients q j*coefficients p k=coefficients p i*coefficients q k := by
  have E := same_degree R P Q
  rw [←E]
  apply Int.eq_of_mul_eq_mul_left R.ns
  rw [switch R.s (coefficients q i),R.eq k,switch (coefficients q i) R.t,
    ←slide R.t (coefficients q i),←R.eq i,slide]

private theorem leading {p q : List Int} {i j : Nat}
    (A : Degree (coefficients p) i) (B : Degree (coefficients q) j) :
    coefficients (product p q) (i+j)=coefficients p i*coefficients q j := by
  rw [product_coeff]
  exact CoefficientPole.Degree.top_mul (A:=IntegerHost.rules) A.1 B.1

/-- Actual independently computed GCD and LCM have the exact product
    of the two rational sources after monic normalization. The two
    displayed leading scalar products restore the originals. -/
theorem product_identity {p q : List Int} {i j : Nat}
    (P : Degree (coefficients p) i) (Q : Degree (coefficients q) j) (k : Nat) :
    let U := canonical (.inl (⟨i,P.2⟩ : Live p) : Live p ∨ Live q)
    let V := normal ⟨i,P.2⟩ ⟨j,Q.2⟩
    (coefficients p i*coefficients q j)*coefficients (product U.row V.row) k =
    (coefficients U.row U.index*coefficients V.row V.index)*coefficients (product p q) k := by
  let HP : Live p := ⟨i,P.2⟩
  let HQ : Live q := ⟨j,Q.2⟩
  let U := canonical (.inl HP : Live p ∨ Live q)
  let V := normal HP HQ
  have E := monicCross (productShape HP HQ) (FiniteFactorDegrees.product_degree U.degree V.degree)
    (FiniteFactorDegrees.product_degree P Q) k
  rw [leading P Q,leading U.degree V.degree] at E
  exact E

#print axioms exact
#print axioms restock
#print axioms rawProduct
#print axioms monicCross
#print axioms product_identity
end CoefficientPole.MasonRawRationalLcm
