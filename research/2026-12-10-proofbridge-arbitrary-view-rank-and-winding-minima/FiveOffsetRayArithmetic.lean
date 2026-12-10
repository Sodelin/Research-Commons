import Lean
namespace FiveOffsetRayArithmetic

/-- Integer affine score loads from the checked finite graph; the graph is not in Lean. -/
theorem ray3 (m n : Nat) (h : 6*m ≤ n+2) :
    6*m-2 ≤ n := by omega

theorem ray4 (m n : Nat) (h : 27*m ≤ 4*n+7) :
    (27*m-4)/4 ≤ n := by omega

theorem ray5 (m n : Nat) (h : 15*m ≤ 2*n+3) :
    (15*m-2)/2 ≤ n := by omega

theorem ray6 (m n : Nat) (h : 17*m ≤ 2*n+3) :
    (17*m-2)/2 ≤ n := by omega

theorem a4pump (m : Nat) (h : 1 ≤ m) :
    (27*(m+4)-4)/4 = (27*m-4)/4 + 27 := by omega

theorem a5pump (m : Nat) (h : 1 ≤ m) :
    (15*(m+2)-2)/2 = (15*m-2)/2 + 15 := by omega

theorem a6pump (m : Nat) (h : 1 ≤ m) :
    (17*(m+2)-2)/2 = (17*m-2)/2 + 17 := by omega

/-- Given paired-crossing charges and a separate exclusion when winding
    is three, the remaining cancellation budget is at least three. -/
theorem windingThreeBudget (ca ct k : Nat)
    (ha : 3 ≤ 1+2*ca) (ht : 3 ≤ 1+2*ct)
    (hs : ca+ct ≤ k) (sat : k ≠ 2) : 3 ≤ k := by omega

#print axioms ray4
#print axioms a4pump
#print axioms a5pump
#print axioms a6pump
#print axioms windingThreeBudget
end FiveOffsetRayArithmetic
