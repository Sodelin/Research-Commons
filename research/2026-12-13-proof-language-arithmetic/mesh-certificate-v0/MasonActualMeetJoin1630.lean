import MasonOverlapCanonical1630
set_option autoImplicit false
namespace CoefficientPole.MasonActualMeetJoin
open MasonOuterWeights MasonOverlapMeetJoin MasonOverlapCanonical
open MasonSingleAcrossRoster (Row Good)
open MasonNestedPairwise (Each Pairwise)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (coefficients)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)

structure Reports (a b : List Entry) where
  meetRows : List Entry
  joinRows : List Entry
  exactProduct : ∀ k, coefficients (product (taggedProduct meetRows) (taggedProduct joinRows)) k =
    coefficients (product (taggedProduct a) (taggedProduct b)) k

def compute (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd)) : Reports a b := by
  let T := MasonOuterOverlap.compile A B Pa Pb
  let P := pairs T.trace (fromEntries a) (fromEntries b)
  let M := meet P
  let J := join P
  refine ⟨canon (entries M),canon (entries J),?_⟩
  apply eval_identifies
  intro x
  rw [product_eval,product_eval,
    canonical_eval _ ((rows_exact M).symm ▸ T.good) ((rows_exact M).symm ▸ T.separated),
    canonical_eval _ ((rows_exact J).symm ▸ T.good) ((rows_exact J).symm ▸ T.separated)]
  have E := meetJoinEval T.trace (fromEntries a) (fromEntries b) x
  change _ = eval x (taggedProduct (entries (fromEntries a)))*eval x (taggedProduct (entries (fromEntries b))) at E
  rw [from_entries,from_entries] at E
  exact E

theorem both_actual (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd)) :
    let T := MasonOuterOverlap.compile A B Pa Pb
    let P := pairs T.trace (fromEntries a) (fromEntries b)
    let S := compute a b A B Pa Pb
    (∃ out : MasonCompactReport.Output (taggedProduct (entries (meet P))),
      MasonCompactReport.compute (taggedProduct (entries (meet P))) = some out ∧ out.entries=S.meetRows) ∧
    (∃ out : MasonCompactReport.Output (taggedProduct (entries (join P))),
      MasonCompactReport.compute (taggedProduct (entries (join P))) = some out ∧ out.entries=S.joinRows) := by
  let T := MasonOuterOverlap.compile A B Pa Pb
  let P := pairs T.trace (fromEntries a) (fromEntries b)
  exact ⟨actual_view (meet P) T.good T.separated,actual_view (join P) T.good T.separated⟩

#print axioms compute
#print axioms both_actual
end CoefficientPole.MasonActualMeetJoin
