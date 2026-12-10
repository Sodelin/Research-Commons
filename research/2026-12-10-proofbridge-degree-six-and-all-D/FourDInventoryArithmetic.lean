import Lean
namespace ProofBridge.FourD

-- Number of cancellation-free positive exceptional labels, after deleting
-- one-for-one equal mass matches, is at most four in any D view.
theorem tier_count_range (k canceled : Int)
    (positive : 1 ≤ k) (canceled_nonneg : 0 ≤ canceled)
    (exceptional : k + canceled = 4) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega

-- The geometric incidence arguments supply these four arithmetic guards.
-- n is the multiplicity in the hidden highest tier, high the high views.
theorem hidden_inventory (n high : Int)
    (active : 1 ≤ n) (h3 : 3 ≤ high) (h4 : high ≤ 4)
    (single_reverse : n = 1 → 2*high ≤ 5)
    (pair_capacity : n = 2 → 4*n-high ≤ 4)
    (three_role_budget : 3 + n ≤ 6) :
    (n = 2 ∧ high = 4) ∨ n = 3 := by omega

theorem only_rank_cases (r : Int) (lo : 0 ≤ r) (hi : r ≤ 2) :
    r = 0 ∨ r = 1 ∨ r = 2 := by omega

#print axioms tier_count_range
#print axioms hidden_inventory
#print axioms only_rank_cases
end ProofBridge.FourD
