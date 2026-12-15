import MasonCanonicalGcd1640
import MasonIntegralBoundary1635
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralCanonicalGcd
open MasonOuterWeights MasonOverlapMeetJoin MasonOverlapCanonical
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open MasonContentDivisibilities (actualRows actualGoods)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (coefficients lastDegree last_spec last_exact)
open StockPolynomialContent (content content_live)
open MasonIntegralBoundary (Integral integral_iff removeStock)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (product scale scale_coeff)
open MasonStripScale (Rel scaled)
open MasonActualLayers (moveDivisor)
open PolynomialPowerWronskian (power)

private theorem powerPrimitive (p : List Int) (P : content p=1) (n : Nat) :
    content (power p n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change content (product p (power p n))=1
    rw [MasonGaussActual.content_mul,P,ih]

theorem taggedPrimitive (es : List Entry) (P : Each Compact (es.map Prod.snd)) :
    content (taggedProduct es)=1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | mk n p =>
      cases P with
      | cons A B =>
        change content (product (power p n) (taggedProduct es))=1
        rw [MasonGaussActual.content_mul,powerPrimitive p A.primitive n,ih B]

theorem canonicalPrimitive (es : List Entry)
    (A : Each MasonSingleAcrossRoster.Good (es.map Prod.snd))
    (B : MasonNestedPairwise.Pairwise (es.map Prod.snd)) :
    content (taggedProduct (canon es))=1 :=
  taggedPrimitive _ (packet es A B).positivePrimitive

abbrev shape {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :=
  taggedProduct (actualRows P Q).meetRows

theorem meetPrimitive {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    content (shape P Q)=1 := by
  let T := MasonOuterOverlap.compile (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  let M := meet (pairs T.trace (fromEntries A.entries) (fromEntries B.entries))
  exact canonicalPrimitive (entries M) ((rows_exact M).symm ▸ T.good) ((rows_exact M).symm ▸ T.separated)

theorem contentImpliesLive {p : List Int} (H : content p≠0) : Live p := by
  cases e : lastDegree p with
  | none =>
    have z := last_spec p
    rw [e] at z
    exact False.elim (H (MasonGaussClose.content_alias (q:=[]) z))
  | some i => exact ⟨i,((last_exact p i).mp e).2⟩

private theorem gcd_live {a b : Nat} (H : a≠0) : Nat.gcd a b≠0 := by
  intro h
  have e := Nat.gcd_dvd_left a b
  rw [h] at e
  exact H (Nat.zero_dvd.mp e)

structure Candidate (p q g : List Int) where
  row : List Int
  live : Live row
  related : Rel g row
  content_exact : content row=Nat.gcd (content p) (content q)

def compute {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Candidate p q (shape P Q) := by
  let n := Nat.gcd (content p) (content q)
  have H : n≠0 := gcd_live (content_live (MasonCompactDomain.source_live P))
  let row := scale (Int.ofNat n) (shape P Q)
  have C : content row=n := by
    rw [MasonGaussClose.signed_content,meetPrimitive P Q]
    exact Nat.mul_one _
  refine ⟨row,contentImpliesLive (fun h=>H (C.symm.trans h)),?_,C⟩
  exact scaled (fun h=>H (Int.ofNat.inj h)) (scale_coeff _ _)

def left {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Integral (compute P Q).row p := by
  let G := compute P Q
  apply removeStock (moveDivisor G.related (MasonContentDivisibilities.product_content P Q).meetLeft) G.live
  rw [G.content_exact]
  exact Nat.gcd_dvd_left _ _

def right {p q : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Integral (compute P Q).row q := by
  let G := compute P Q
  apply removeStock (moveDivisor G.related (MasonContentDivisibilities.product_content P Q).meetRight) G.live
  rw [G.content_exact]
  exact Nat.gcd_dvd_right _ _

private theorem liveDivisor {d p : List Int} (T : Integral d p) (P : Live p) : Live d :=
  let E := StockQuotientDegree.recover (StockPolynomialPacking.lift T) P
  ⟨_,E.divisorExact.2⟩

def greatest {p q d : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B)
    (L : Integral d p) (R : Integral d q) : Integral d (compute P Q).row := by
  let G := compute P Q
  let T := MasonCanonicalGcd.actual_greatest P Q (StockPolynomialPacking.lift L) (StockPolynomialPacking.lift R)
  have live := liveDivisor L (MasonCompactDomain.source_live P)
  apply removeStock (MasonStripScale.move G.related T) live
  rw [G.content_exact]
  exact Nat.dvd_gcd ((integral_iff live).mp ⟨L⟩).2 ((integral_iff live).mp ⟨R⟩).2

theorem exact {p q d : List Int} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Nonempty (Integral d (compute P Q).row) ↔ Nonempty (Integral d p) ∧ Nonempty (Integral d q) := by
  constructor
  · intro ⟨D⟩
    let G := compute P Q
    have live := liveDivisor D G.live
    let L := left P Q
    let R := right P Q
    have C := ((integral_iff live).mp ⟨D⟩).2
    exact ⟨⟨removeStock (StockEuclideanTransfer.trans (StockPolynomialPacking.lift D) (StockPolynomialPacking.lift L))
      live (Nat.dvd_trans C ((integral_iff G.live).mp ⟨L⟩).2)⟩,
      ⟨removeStock (StockEuclideanTransfer.trans (StockPolynomialPacking.lift D) (StockPolynomialPacking.lift R))
      live (Nat.dvd_trans C ((integral_iff G.live).mp ⟨R⟩).2)⟩⟩
  · intro ⟨⟨L⟩,⟨R⟩⟩
    exact ⟨greatest P Q L R⟩

#print axioms taggedPrimitive
#print axioms canonicalPrimitive
#print axioms compute
#print axioms greatest
#print axioms exact
end CoefficientPole.MasonIntegralCanonicalGcd
