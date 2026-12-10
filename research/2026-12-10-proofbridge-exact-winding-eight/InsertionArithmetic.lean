import Lean
namespace InsertionArithmetic

/-- The counts are premises from the hand seam argument, not geometry checked here. -/
theorem safePhaseCount (gap marks : Nat) (hgap : 14 ≤ gap)
    (hcount : marks ≤ 12 + 8 - 7) : marks < gap := by omega

/-- A zero signed first moment of the translated menu forces eight splices. -/
theorem spliceCount (D b : Int)
    (zeroMoment : -(8 * D + b) + 8 * (D + 1) = 0) :
    b = 8 := by omega

theorem rowCostStep (a rows splice : Nat)
    (hr : rows = 8 * (a + 1) + 10) (hb : splice = 8) :
    rows + splice = 8 * ((a + 1) + 1) + 10 := by omega

/-- Exact finite anchor inequalities for the five literal bases. -/
theorem anchorRows :
    8 * (10+1) + 10 = (98 : Nat) ∧
    8 * (11+1) + 10 = 106 ∧ 8 * (12+1) + 10 = 114 ∧
    8 * (13+1) + 10 = 122 ∧ 8 * (14+1) + 10 = 130 := by decide

#print axioms safePhaseCount
#print axioms spliceCount
#print axioms rowCostStep
#print axioms anchorRows
end InsertionArithmetic
