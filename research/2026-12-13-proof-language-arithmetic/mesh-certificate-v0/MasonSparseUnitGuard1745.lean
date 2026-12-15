import MasonGeneralRationalABC1740
import MasonActualCanonicalLcm1645
set_option autoImplicit false
namespace CoefficientPole.MasonSparseUnitGuard
open MasonCompactReport (Output compute)
open MasonActualCanonicalLcm (meet sameStock)
open MasonActualMeetJoin (both_actual)
open MasonContentDivisibilities (actualGoods actualRows product_content)
open MasonCanonicalGcd (actual_greatest)
open StockPolynomialPacking (Divides Bezout)
open IntegerPseudoEuclid (combine Live)
open MasonStripScale (Rel)
open MasonStripRunScale (source_scan)
open ListDegree (coefficients lastDegree last_exact)
open StockSparseBasis (taggedProduct)
open MasonOuterWeights (entries fromEntries rows_exact)
open MasonOverlapMeetJoin (pairs)
open MasonOverlapCanonical (canon canonical_eval)
open MasonOuterOverlap (compile)

def meetStock {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) :
    Rel (meet P Q) (combine p q).row := by
  let H := product_content P Q
  let R := ActualStockGcd.common_receipts p q
  let T := StockQuotientDegree.recover H.meetLeft (MasonCompactDomain.source_live P)
  have l : Live (meet P Q) := ⟨T.divisor,T.divisorExact.2⟩
  exact sameStock
    (ActualStockGcd.greatest_receipt H.meetLeft H.meetRight)
    (actual_greatest P Q R.1 R.2)
    l (IntegerPseudoEuclid.combine_live p q (.inl (MasonCompactDomain.source_live P)))

theorem empty_of_degree {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) :
    (actualRows P Q).meetRows=[] ↔ lastDegree (meet P Q)=some 0 := by
  let T := compile (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  let W := MasonOverlapMeetJoin.meet (pairs T.trace (fromEntries A.entries) (fromEntries B.entries))
  obtain ⟨O,H,S⟩ := (both_actual A.entries B.entries (actualGoods P) (actualGoods Q) A.pairwise B.pairwise).1
  change O.entries=(actualRows P Q).meetRows at S
  change compute (taggedProduct (entries W))=some O at H
  have e : Rel (meet P Q) (taggedProduct (entries W)) :=
    MasonCompactRecode.coefficientsAlias (IntegerRowArithmetic.eval_identifies _ _
      (canonical_eval (entries W) ((rows_exact W).symm ▸ T.good) ((rows_exact W).symm ▸ T.separated)))
  rw [←S,source_scan e]
  exact MasonCompactDomain.empty_iff_constant H

theorem empty_iff {p q : List Int} {A : Output p} {B : Output q}
    (P : compute p=some A) (Q : compute q=some B) :
    (actualRows P Q).meetRows=[] ↔ Nonempty (Bezout p q) := by
  rw [empty_of_degree P Q,source_scan (meetStock P Q)]
  exact MasonCoprimeGuardClean.exact_guard p q

/-- Runs actual compact decomposition on both live rows, then checks
    whether their primitive intersection dictionary has any entry.
    Intentionally ignores common nonzero coefficient content. -/
def test (p q : List Int) : Bool :=
  match P : compute p,Q : compute q with
  | some _,some _ => (actualRows P Q).meetRows.isEmpty
  | _,_ => false

private theorem empty_test {a : Type} (es : List a) : es.isEmpty=true ↔ es=[] := by
  cases es with
  | nil => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | cons _ _ => exact ⟨fun e=>False.elim (Bool.noConfusion e),fun e=>False.elim (List.noConfusion e)⟩

theorem exact (p q : List Int) :
    test p q=true ↔ Live p ∧ Live q ∧ Nonempty (Bezout p q) := by
  unfold test
  split
  · rename_i P Q
    have e := (empty_test _).trans (empty_iff P Q)
    exact ⟨fun h=>⟨MasonCompactDomain.source_live P,MasonCompactDomain.source_live Q,e.mp h⟩,fun h=>e.mpr h.2.2⟩
  · rename_i N
    exact ⟨fun h=>False.elim (Bool.noConfusion h),fun H=>False.elim (by
      obtain ⟨Op,e⟩ := MasonCompactDomain.accepted_iff_live p |>.mpr H.1
      obtain ⟨Oq,f⟩ := MasonCompactDomain.accepted_iff_live q |>.mpr H.2.1
      exact N Op Oq e f)⟩

#print axioms meetStock
#print axioms empty_iff
#print axioms exact
end CoefficientPole.MasonSparseUnitGuard
