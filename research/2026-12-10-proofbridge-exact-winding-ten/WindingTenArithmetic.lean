import Std

namespace WindingTen

/-- Arithmetic partition of the hand proof's smoothing invariants.
Does not establish those invariants for bipartite cycles. -/
theorem smoothingCases (C z g neg e : Nat)
    (bounded : C ≤ 12)
    (counts : C + 1 = 10 + z + 2 * neg + g)
    (evenRank : g % 2 = 0)
    (traceCost : 9 + g + 6 * neg + e ≤ 12) :
    neg = 0 ∧ (
      (C = 9 ∧ z = 0 ∧ g = 0) ∨
      (C = 10 ∧ z = 1 ∧ g = 0) ∨
      (C = 11 ∧ ((z = 0 ∧ g = 2) ∨ (z = 2 ∧ g = 0))) ∨
      (C = 12 ∧ ((z = 1 ∧ g = 2) ∨ (z = 3 ∧ g = 0)))) := by
  omega

/-- Arithmetic coverage only: direct, insert to the reference, or contract.
The seam construction and its preservation are not formalized here. -/
theorem gapCases (a C : Nat) (ha : 10 ≤ a) (hc : 9 ≤ C ∧ C ≤ 12) :
    (10 ≤ a ∧ a ≤ 24 - C) ∨
    (24 - C < a ∧ a ≤ 58 - 2*C) ∨
    (58 - 2*C < a) := by
  omega

theorem gapTable (C : Nat) (hc : 9 ≤ C ∧ C ≤ 12) :
    (C = 9 ∧ 24-C = 15 ∧ 58-2*C = 40) ∨
    (C = 10 ∧ 24-C = 14 ∧ 58-2*C = 38) ∨
    (C = 11 ∧ 24-C = 13 ∧ 58-2*C = 36) ∨
    (C = 12 ∧ 24-C = 12 ∧ 58-2*C = 34) := by
  omega

/-- Assemble only the final numerical inference; bounds and exclusion are hypotheses. -/
theorem finish (a N : Nat)
    (lower : 10*(a+1)+12 ≤ N) (upper : N ≤ 10*(a+1)+13)
    (excluded : N ≠ 10*(a+1)+12) : N = 10*a+23 := by
  omega

#print axioms smoothingCases
#print axioms gapCases
#print axioms gapTable
#print axioms finish

end WindingTen
