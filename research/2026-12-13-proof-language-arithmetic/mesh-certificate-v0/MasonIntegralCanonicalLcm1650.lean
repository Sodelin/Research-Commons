import MasonActualCanonicalLcm1645
import MasonIntegralCanonicalGcd1645
import MasonIntegralLcm1640
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralCanonicalLcm
open MasonOuterWeights
open MasonOverlapMeetJoin (join pairs)
open MasonOverlapCanonical (canon)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open MasonContentDivisibilities (actualRows actualGoods)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (coefficients)
open StockPolynomialContent (content content_live)
open MasonIntegralBoundary (Integral integral_iff removeStock)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (product scale scale_coeff)
open MasonStripScale (Rel scaled move)
open MasonActualLayers (moveDivisor)
open PolynomialPowerWronskian (power)
open MasonGaussSigned (PosLead one multiply powerLead)
open MasonCompactReport (Output compute)

abbrev shape {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :=
  MasonActualCanonicalLcm.join P Q

def shapes {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Each Compact ((actualRows P Q).joinRows.map Prod.snd) := by
  let T := MasonOuterOverlap.compile (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  let J := join (pairs T.trace (fromEntries A.entries) (fromEntries B.entries))
  exact (MasonOverlapCanonical.packet (entries J)
    ((rows_exact J).symm ▸ T.good) ((rows_exact J).symm ▸ T.separated)).positivePrimitive

theorem primitive {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    content (shape P Q)=1 :=
  MasonIntegralCanonicalGcd.taggedPrimitive _ (shapes P Q)

def taggedLead :
    (es : List Entry) → Each Compact (es.map Prod.snd) → PosLead (taggedProduct es)
  | [],_ => one
  | (n,p)::es,.cons A B =>
    multiply (powerLead ⟨A.degree,A.exact,A.lead⟩ n) (taggedLead es B)

def scaleLead {p : List Int} {s : Int} (P : PosLead p) (S : 0<s) : PosLead (scale s p) :=
  ⟨P.n,(FiniteFactorDegrees.scale_degree _ (Int.ne_of_gt S) _ _).mpr P.deg,
    (scale_coeff _ _ _).symm ▸ SignedOrderCore.mulPos S P.lead⟩

private theorem lcm_live {a b : Nat} (A : a≠0) (B : b≠0) : Nat.lcm a b≠0 := by
  intro z
  have H := Nat.gcd_mul_lcm a b
  rw [z,Nat.mul_zero] at H
  exact Nat.mul_ne_zero A B H.symm

structure Candidate (p q g : List Int) where
  row : List Int
  leading : PosLead row
  related : Rel g row
  content_exact : content row=Nat.lcm (content p) (content q)

def Candidate.live {p q g : List Int} (C : Candidate p q g) : Live C.row :=
  ⟨C.leading.n,C.leading.deg.2⟩

/-- The literal integer LCM uses the max-exponent output of the joint
    refinement for its shape and the independently computed LCM of contents. -/
def candidate {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Candidate p q (shape P Q) := by
  let n := Nat.lcm (content p) (content q)
  have L := lcm_live (content_live (MasonCompactDomain.source_live P))
      (content_live (MasonCompactDomain.source_live Q))
  have H : 0 < (Int.ofNat n : Int) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero L)
  let row := scale (Int.ofNat n) (shape P Q)
  refine ⟨row,scaleLead (taggedLead _ (shapes P Q)) H,scaled (Int.ne_of_gt H) (scale_coeff _ _),?_⟩
  rw [MasonGaussClose.signed_content,primitive P Q]
  exact Nat.mul_one _

def left {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Integral p (candidate P Q).row := by
  let C := candidate P Q
  apply removeStock (move C.related (MasonActualCanonicalLcm.left P Q))
    (MasonCompactDomain.source_live P)
  rw [C.content_exact]
  exact Nat.dvd_lcm_left _ _

def right {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Integral q (candidate P Q).row := by
  let C := candidate P Q
  apply removeStock (move C.related (MasonActualCanonicalLcm.right P Q))
    (MasonCompactDomain.source_live Q)
  rw [C.content_exact]
  exact Nat.dvd_lcm_right _ _

def least {p q m : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B)
    (L : Integral p m) (R : Integral q m) : Integral (candidate P Q).row m := by
  let C := candidate P Q
  let T := MasonActualCanonicalLcm.least P Q
    (StockPolynomialPacking.lift L) (StockPolynomialPacking.lift R)
  apply removeStock (moveDivisor C.related T) C.live
  rw [C.content_exact]
  exact Nat.lcm_dvd ((integral_iff (MasonCompactDomain.source_live P)).mp ⟨L⟩).2
    ((integral_iff (MasonCompactDomain.source_live Q)).mp ⟨R⟩).2

theorem exact_iff {p q m : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Nonempty (Integral (candidate P Q).row m) ↔ Nonempty (Integral p m) ∧ Nonempty (Integral q m) := by
  constructor
  · intro ⟨D⟩
    let C := candidate P Q
    let L := left P Q
    let R := right P Q
    have X := ((integral_iff C.live).mp ⟨D⟩).2
    exact ⟨⟨removeStock (StockEuclideanTransfer.trans (StockPolynomialPacking.lift L)
      (StockPolynomialPacking.lift D)) (MasonCompactDomain.source_live P)
        (Nat.dvd_trans ((integral_iff (MasonCompactDomain.source_live P)).mp ⟨L⟩).2 X)⟩,
      ⟨removeStock (StockEuclideanTransfer.trans (StockPolynomialPacking.lift R)
      (StockPolynomialPacking.lift D)) (MasonCompactDomain.source_live Q)
        (Nat.dvd_trans ((integral_iff (MasonCompactDomain.source_live Q)).mp ⟨R⟩).2 X)⟩⟩
  · intro ⟨⟨L⟩,⟨R⟩⟩
    exact ⟨least P Q L R⟩

#print axioms primitive
#print axioms taggedLead
#print axioms candidate
#print axioms exact_iff
end CoefficientPole.MasonIntegralCanonicalLcm
