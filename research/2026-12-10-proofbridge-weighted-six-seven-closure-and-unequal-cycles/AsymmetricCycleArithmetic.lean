import Lean
namespace ProofBridge.AsymmetricArithmetic
-- c stands for b-1; B stands for b*U-J; T is the common theoretical threshold.
theorem gap_shorter (b U other : Int) 
    (budget : other ≤ (b-1)*(U-1)) :
    b*(U-1)-other+1 ≥ U := by
  have h : (b-1)*(U-1) = b*(U-1)-(U-1) := by
    rw [Int.sub_mul, Int.one_mul]
  omega

theorem strands_cannot_both_rise (U budget down s : Int)
    (hU : 2 ≤ U) (h : -1 ≤ s) (counts : down = budget+U+s) :
    budget < down := by omega

theorem sharp_boundary_rows (B L T δ : Int)
    (hl : L=B-1) (ht : T=B+1) (ge : T ≤ δ) :
    1 ≤ δ-B ∧ δ-B < δ-L ∧ 2 ≤ δ-L := by omega

#print axioms gap_shorter
#print axioms strands_cannot_both_rise
#print axioms sharp_boundary_rows
end ProofBridge.AsymmetricArithmetic
