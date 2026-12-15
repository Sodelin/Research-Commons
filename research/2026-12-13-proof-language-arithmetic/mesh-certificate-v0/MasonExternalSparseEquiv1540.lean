import MasonExternalSparse1540
set_option autoImplicit false
namespace CoefficientPole.MasonExternalSparse
open MasonRawMultiplicityBasis (Basis powers)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open StockSparseBasis (Entry compact taggedProduct)
open StockSparsePadding (Shape compact_fits cert_shape pad)
open IntegerRowArithmetic (scale scale_coeff)
open ListDegree (coefficients)

private def keep {F : List Int → Type} (n : Nat) {ps : List (List Int)}
    (C : Each F ps) : Each F ((compact n ps).map Prod.snd) :=
  match C with
  | .nil => .nil
  | .cons H t => by
    unfold compact
    split
    · exact .cons H (keep (n+1) t)
    · exact keep (n+1) t

private theorem source_tag {q : List Int} {rs : List Entry} (h : q∈rs.map Prod.snd) :
    ∃ e,e∈rs ∧ e.2=q := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    cases h with
    | head => exact ⟨r,.head _,rfl⟩
    | tail _ h =>
      obtain ⟨e,m,z⟩ := ih h
      exact ⟨e,.tail _ m,z⟩

def fromDense {p : List Int} (B : Basis p) (C : Each Compact B.rows) :
    Packet p (compact 1 B.rows) := by
  refine ⟨keep 1 C,?_,MasonCompactReport.filterPairs 1 B.pairwise,B.l,B.r,B.liveL,B.liveR,?_⟩
  · intro q h
    obtain ⟨entry,E,rfl⟩ := source_tag h
    exact B.squarefree _ (MasonCompactReport.member 1 B.rows entry E)
  · intro k
    rw [scale_coeff,scale_coeff,StockSparseBasis.compact_coeff C]
    exact (scale_coeff _ _ _).symm.trans ((B.coeff k).trans (scale_coeff _ _ _))

theorem dense_iff {p : List Int} {entries : List Entry} {len : Nat}
    (S : Shape 1 len entries) :
    Nonempty (Packet p entries) ↔
      ∃ B : Basis p,B.rows=pad 1 len entries ∧ Nonempty (Each Compact B.rows) ∧ compact 1 B.rows=entries := by
  constructor
  · exact fun ⟨T⟩=>reconstructs S T
  · intro ⟨B,_,⟨C⟩,e⟩
    exact ⟨e ▸ fromDense B C⟩

/-- The raw producer is exactly characterized by externally checkable
    finite data: in-range and ordered positive tags, canonical coefficient
    rows, squarefree/pairwise receipts, and exact stocked identity. -/
theorem actual_iff {p : List Int} {entries : List Entry} :
    (∃ out : MasonCompactReport.Output p,
      MasonCompactReport.compute p=some out ∧ out.entries=entries) ↔
    ∃ len : Nat,Shape 1 len entries ∧ Nonempty (Packet p entries) := by
  constructor
  · intro ⟨out,H,E⟩
    have C := MasonIndependentCanonicalClient.entries_projection p
    rw [H] at C
    cases h : MasonNormalizedBasis.compute p with
    | none =>
      rw [h] at C
      cases C
    | some B =>
      rw [h] at C
      have eq : compact 1 B.rows=entries := (Option.some.inj C).symm.trans E
      obtain ⟨P⟩ := MasonBasisProperties.actual_compact h
      exact ⟨B.rows.length,eq ▸ cert_shape (compact_fits 1 B.rows),⟨eq ▸ fromDense B P⟩⟩
  · intro ⟨len,S,⟨R⟩⟩
    exact external_agrees S R

#print axioms fromDense
#print axioms dense_iff
#print axioms actual_iff
end CoefficientPole.MasonExternalSparse

