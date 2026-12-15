import MasonCompactDomain1540
import MasonExternalSparseEquiv1540
set_option autoImplicit false
namespace CoefficientPole.MasonActualMergeAdapter
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open MasonRawMultiplicityBasis (Basis)
open MasonCompactReport (Output compute)
open MasonNormalizedBasis (positiveStocks canonicalStocks)
open MasonSignedContentReadout (signed)
open MasonExternalSparse (Packet)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale_coeff)

private def dense_normal {p : List Int} {B : Basis p}
    (h : MasonNormalizedBasis.compute p=some B) : Each Compact B.rows := by
  unfold MasonNormalizedBasis.compute at h
  cases e : MasonRawMultiplicityBasis.compute p with
  | none =>
    rw [e] at h
    cases h
  | some W =>
    rw [e] at h
    have E := Option.some.inj h
    rw [←E,MasonBasisProperties.positive_keeps,MasonStockRatioReduce.keep_rows]
    exact MasonBasisProperties.proofs W.rows W.squarefree

private theorem signed_live {p : List Int} {O : Output p} (H : compute p=some O) :
    signed p≠0 := by
  obtain ⟨k,Z⟩ := MasonCompactDomain.source_live H
  intro h
  have E := O.identity k
  rw [scale_coeff,h,Int.zero_mul] at E
  exact Z E

/-- The actual compact output itself carries every fact needed to form
    a full external overlap packet. No fresh factorization or guessed
    content/stock participates in extracting this input certificate. -/
def packet {p : List Int} {O : Output p} (H : compute p=some O) :
    Packet p O.entries := by
  have nz := signed_live H
  unfold compute at H
  split at H
  · cases H
  · rename_i B h
    have e := Option.some.inj H
    rw [←e]
    let D := MasonExternalSparse.fromDense B (dense_normal h)
    refine ⟨D.positivePrimitive,D.squarefreeRows,D.pairwiseRows,1,signed p,
      by decide,nz,fun k=>?_⟩
    have Q := (MasonCompactReport.produce B h).identity k
    rw [scale_coeff,Int.one_mul]
    exact Q

theorem external_span {p : List Int} {O : Output p} (H : compute p=some O) :
    ∃ len,StockSparsePadding.Shape 1 len O.entries := by
  obtain ⟨n,S,_⟩ := MasonExternalSparse.actual_iff.mp ⟨O,H,rfl⟩
  exact ⟨n,S⟩

#print axioms packet
#print axioms external_span
end CoefficientPole.MasonActualMergeAdapter
