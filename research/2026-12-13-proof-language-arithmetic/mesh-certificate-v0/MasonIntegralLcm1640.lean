import MasonStockLcm1640
import MasonIntegralBoundary1635
import Init.Data.Nat.Lcm
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralLcm
open IntegerPseudoEuclid (Live)
open MasonIntegralBoundary (Integral integral_iff Stocked)
open StockPolynomialContent (content content_live)
open MasonStockLcm (computedRow)
open IntegerRowArithmetic (scale scale_coeff)
open MasonStripScale (Rel scaled move flip)
open MasonActualLayers (moveDivisor)

private theorem raw_live {p q : List Int} (P : Live p) (Q : Live q) : Live (computedRow p q) := by
  let T := ActualStockGcd.common_receipts p q
  let a := StockQuotientDegree.recover T.1 P
  let b := StockQuotientDegree.recover T.2 Q
  have H := FinitePolynomialPacking.product_degree a.divisorExact
    (FinitePolynomialPacking.product_degree a.quotientExact b.quotientExact)
  exact ⟨_,H.2⟩

private theorem nonzero_lcm {a b : Nat} (A : a≠0) (B : b≠0) : Nat.lcm a b≠0 := by
  intro z
  have h := Nat.gcd_mul_lcm a b
  rw [z,Nat.mul_zero] at h
  exact Nat.mul_ne_zero A B h.symm

structure Candidate (p q : List Int) where
  row : List Int
  live : Live row
  shape : Rel (computedRow p q) row
  content_exact : content row=Nat.lcm (content p) (content q)

/-- The positive primitive shape comes from actual raw stocked Euclid;
    the smallest permissible coefficient stock is the integer LCM of
    the two input contents. -/
def compute {p q : List Int} (P : Live p) (Q : Live q) : Candidate p q := by
  let A := MasonNormalizedBasis.canonicalRow (computedRow p q) (raw_live P Q)
  let n := Nat.lcm (content p) (content q)
  have z : Int.ofNat n≠0 := fun h=>nonzero_lcm (content_live P) (content_live Q) (Int.ofNat.inj h)
  let row := scale (Int.ofNat n) A.row
  let D := (FiniteFactorDegrees.scale_degree _ z _ _).mpr A.degree
  refine ⟨row,⟨_,D.2⟩,MasonStripRunScale.trans A.related (scaled z (scale_coeff _ _)),?_⟩
  rw [MasonGaussClose.signed_content,A.primitiveContent]
  exact Nat.mul_one _

def left {p q : List Int} (P : Live p) (Q : Live q) : Integral p (compute P Q).row := by
  let A := compute P Q
  apply MasonIntegralBoundary.removeStock (move A.shape (MasonStockLcm.computed_left _ _)) P
  rw [A.content_exact]
  exact Nat.dvd_lcm_left _ _

def right {p q : List Int} (P : Live p) (Q : Live q) : Integral q (compute P Q).row := by
  let A := compute P Q
  apply MasonIntegralBoundary.removeStock (move A.shape (MasonStockLcm.computed_right _ _)) Q
  rw [A.content_exact]
  exact Nat.dvd_lcm_right _ _

def least {p q m : List Int} (P : Live p) (Q : Live q) (L : Integral p m) (R : Integral q m) :
    Integral (compute P Q).row m := by
  let A := compute P Q
  let T := MasonStockLcm.computed_least (.inl P)
    (StockPolynomialPacking.lift L) (StockPolynomialPacking.lift R)
  apply MasonIntegralBoundary.removeStock (moveDivisor A.shape T) A.live
  rw [A.content_exact]
  exact Nat.lcm_dvd ((integral_iff P).mp ⟨L⟩).2 ((integral_iff Q).mp ⟨R⟩).2

theorem exact {p q m : List Int} (P : Live p) (Q : Live q) :
    Nonempty (Integral (compute P Q).row m) ↔ Nonempty (Integral p m) ∧ Nonempty (Integral q m) := by
  constructor
  · intro ⟨D⟩
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · let T := StockEuclideanTransfer.trans (StockPolynomialPacking.lift (left P Q)) (StockPolynomialPacking.lift D)
      exact MasonIntegralBoundary.removeStock T P (Nat.dvd_trans ((integral_iff P).mp ⟨left P Q⟩).2
        ((integral_iff (compute P Q).live).mp ⟨D⟩).2)
    · let T := StockEuclideanTransfer.trans (StockPolynomialPacking.lift (right P Q)) (StockPolynomialPacking.lift D)
      exact MasonIntegralBoundary.removeStock T Q (Nat.dvd_trans ((integral_iff Q).mp ⟨right P Q⟩).2
        ((integral_iff (compute P Q).live).mp ⟨D⟩).2)
  · intro ⟨⟨L⟩,⟨R⟩⟩
    exact ⟨least P Q L R⟩

theorem fixture : (compute (p:=[2,2]) (q:=[3,3]) ⟨0,by decide⟩ ⟨0,by decide⟩).row=[6,6] := rfl

#print axioms compute
#print axioms least
#print axioms exact
#print axioms fixture
end CoefficientPole.MasonIntegralLcm
