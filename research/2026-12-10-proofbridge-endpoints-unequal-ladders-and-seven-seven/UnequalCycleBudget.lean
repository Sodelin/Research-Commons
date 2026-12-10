import Lean
namespace ProofBridge.UnequalCycleBudget

-- F is the one-extra endpoint for the specified R,b; lower budgets being
-- impossible is a hand theorem. The constructive length lands at k=2 here.
theorem band_arithmetic (F m d : Int)
    (h : F < m ∧ m ≤ 2*F-1) (hd : d=F-1) :
    d < m-1 ∧ m-1 ≤ 2*d ∧ 0 < d := by omega

theorem floor_and_witness (baseline N : Int)
    (lower : baseline+2 ≤ N) (witness : N ≤ baseline+2) :
    N = baseline+2 := by omega

theorem three_piece_cover (τ a b upper : Int)
    (ht : 0 ≤ τ ∧ τ ≤ upper) :
    (0 ≤ τ ∧ τ ≤ a) ∨ (a ≤ τ ∧ τ ≤ b) ∨ (b ≤ τ ∧ τ ≤ upper) := by omega

#print axioms band_arithmetic
#print axioms floor_and_witness
#print axioms three_piece_cover
end ProofBridge.UnequalCycleBudget
