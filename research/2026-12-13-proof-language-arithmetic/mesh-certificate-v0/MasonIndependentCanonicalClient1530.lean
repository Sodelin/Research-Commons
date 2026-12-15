import MasonCompactReport1515
import MasonSparseExtension1525
import MasonCompactUnique1530
set_option autoImplicit false
namespace CoefficientPole.MasonIndependentCanonicalClient
open MasonRawMultiplicityBasis (Basis powers)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open StockSparseBasis (compact taggedProduct)
open MasonStockRatioReduce (reduce keep_rows)
open MasonNormalizedBasis (positiveStocks)
open MasonSignedContentReadout (signed)
open StockPolynomialContent (content)
open ListDegree (coefficients last_exact lastDegree)
open IntegerDegree (Degree)
open IntegerRowArithmetic (scale scale_coeff)
open IntegerPseudoEuclid (Live)
open SignedOrderCore PairArithmetic

abbrev stocks {p : List Int} (B : Basis p) := positiveStocks (reduce B)

theorem same_rows {p : List Int} (B : Basis p) : (stocks B).rows=B.rows :=
  (MasonBasisProperties.positive_keeps _).trans (keep_rows B)

private theorem signed_from {p : List Int} {r : Int} {n : Nat}
    (R : r.natAbs=content p) (D : Degree (coefficients p) n)
    (E : (0<r ↔ 0<coefficients p n)) :
    r=signed p := by
  unfold signed
  rw [(last_exact _ _).mpr D,←R]
  change r=(if 0<coefficients p n then Int.ofNat r.natAbs else -(Int.ofNat r.natAbs))
  by_cases H : 0<coefficients p n
  · rw [if_pos H]
    exact Int.eq_natAbs_of_nonneg (Int.le_of_lt (E.mpr H))
  · rw [if_neg H]
    have T : r≤0 := Int.le_of_not_gt (fun w=>H (E.mp w))
    have U : 0≤ -r := by
      have z := Int.neg_le_neg T
      rw [Int.neg_zero] at z
      exact z
    have z := Int.eq_natAbs_of_nonneg U
    rw [Int.natAbs_neg] at z
    exact (Int.neg_neg r).symm.trans (congrArg Int.neg z)

/-- Independent certificates need not supply primitive numerator or
    denominator stocks. Reducing their arbitrary stocks gives exactly
    the source's signed coefficient content, not just a proportional row. -/
theorem stock_readout {p : List Int} (B : Basis p) (C : Each Compact B.rows) :
    (stocks B).l=1 ∧ (stocks B).r=signed p ∧ Live p := by
  let W := stocks B
  have Hc : Each Compact W.rows := (same_rows B).symm ▸ C
  let L := MasonGaussSigned.powersLead Hc 1
  have gp := MasonGaussClose.primitive_powers
    (fun {_ _}=>MasonGaussActual.primitive_product) W.rows (MasonGaussSigned.each_content Hc) 1
  have hp := MasonStockReducedProperties.positiveStock (reduce B)
  have hred := (MasonStockReducedProperties.positive_keeps_gcd (reduce B)).trans
    (MasonStockReducedProperties.reduced_coprime B)
  obtain ⟨hl,hr⟩ := MasonGaussClose.stock_of_primitive_product W hp hred gp
  have e (k : Nat) : coefficients p k=W.r*coefficients (powers 1 W.rows) k := by
    have v := W.coeff k
    rw [scale_coeff,scale_coeff,hl,Int.one_mul] at v
    exact v
  have D : Degree (coefficients p) L.n := by
    refine ⟨fun k hk=>?_,?_⟩
    · rw [e,L.deg.1 k hk,Int.mul_zero]
    · rw [e]
      exact IntegerVanishing.product_nonzero W.liveR L.deg.2
  have P : (0<W.r ↔ 0<coefficients p L.n) := by
    rw [e,timesComm W.r]
    exact ⟨mulPos L.lead,reflectPos L.lead⟩
  exact ⟨hl,signed_from hr D P,L.n,D.2⟩

theorem independent_identity {p : List Int} (B : Basis p) (C : Each Compact B.rows) (k : Nat) :
    coefficients p k=coefficients (scale (signed p) (taggedProduct (compact 1 B.rows))) k := by
  have H := stock_readout B C
  have e := (stocks B).coeff k
  rw [H.1,H.2.1,same_rows,scale_coeff,Int.one_mul] at e
  rw [scale_coeff,StockSparseBasis.compact_coeff C]
  exact e.trans (scale_coeff _ _ _)

theorem entries_projection (p : List Int) :
    (MasonCompactReport.compute p).map (fun S=>S.entries) =
      (MasonNormalizedBasis.compute p).map (fun B=>compact 1 B.rows) := by
  unfold MasonCompactReport.compute
  split
  · rename_i e
    exact (congrArg (fun x : Option (Basis p)=>x.map (fun B=>compact 1 B.rows)) e).symm
  · rename_i B e
    exact (congrArg (fun x : Option (Basis p)=>x.map (fun B=>compact 1 B.rows)) e).symm

theorem accepted {p : List Int} (B : Basis p) (C : Each Compact B.rows) :
    ∃ out : MasonCompactReport.Output p,MasonCompactReport.compute p=some out := by
  have live := (stock_readout B C).2.2
  let X := MasonRosterDegrees.degreeScan p live
  have e := (last_exact _ _).mpr X.2
  have run_ne : StockDerivativeStrip.run p≠none := by
    unfold StockDerivativeStrip.run
    split
    · rename_i w
      cases e.symm.trans w
    · intro z
      cases z
  unfold MasonCompactReport.compute
  split
  · rename_i h
    unfold MasonNormalizedBasis.compute MasonRawMultiplicityBasis.compute at h
    cases t : StockDerivativeStrip.run p with
    | none => exact False.elim (run_ne t)
    | some T =>
      rw [t] at h
      cases h
  · exact ⟨_,rfl⟩

/-- Independently certified input yields the same literal list of
    tagged rows as the actual normalized sparse report. -/
theorem actual_unique {p : List Int} (A : Basis p) (C : Each Compact A.rows) :
    ∃ out : MasonCompactReport.Output p,
      MasonCompactReport.compute p=some out ∧ out.entries=compact 1 A.rows := by
  obtain ⟨out,ho⟩ := accepted A C
  have proj := entries_projection p
  rw [ho] at proj
  cases e : MasonNormalizedBasis.compute p with
  | none =>
    rw [e] at proj
    cases proj
  | some B =>
    rw [e] at proj
    have H : out.entries=compact 1 B.rows := Option.some.inj proj
    have Tc := MasonBasisProperties.actual_compact e
    obtain ⟨Bc⟩ := Tc
    cases rr : StockDerivativeStrip.run p with
    | none =>
      unfold MasonNormalizedBasis.compute MasonRawMultiplicityBasis.compute at e
      rw [rr] at e
      cases e
    | some Th =>
      exact ⟨out,ho,H.trans (MasonCompactUnique.sparse_unique Th.2.trace B A Bc C)⟩

#print axioms actual_unique
#print axioms stock_readout
#print axioms independent_identity
#print axioms entries_projection
#print axioms accepted
end CoefficientPole.MasonIndependentCanonicalClient

