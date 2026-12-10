import Lean
namespace ProofBridge.MidpointK3

-- Six endpoint levels after first + signed ordinary runs; x0=0.
theorem endpoints (R A : Int) :
    let x1 := R+A
    let x2 := x1+R+(R-2)
    let x3 := x2+R+(R-2)
    let x4 := x3+(1-R)-(R-3)
    let x5 := x4-(R+1)-(R-3)
    let x6 := x5-(R+1)-(A+1)
    x2 = 3*R+A-2 ∧ x3 = 5*R+A-4 ∧ x4 = 3*R+A ∧
      x5 = R+A+2 ∧ x6 = 0 := by dsimp; omega

theorem ordered_intervals (R A : Int) (ha : 1 ≤ A)
    (hA : A ≤ R-2) :
    0 ≤ A+1 ∧ A+1 < R ∧ R ≤ R+A ∧ R+A < R+A+2 ∧
      R+A+2 ≤ 2*R+A-1 ∧ 2*R+A-1 < 2*R+A ∧
      2*R+A ≤ 3*R+A-2 ∧ 3*R+A-2 < 3*R+A ∧
      3*R+A ≤ 4*R+A-3 ∧ 4*R+A-3 < 4*R+A-2 ∧
      4*R+A-2 ≤ 5*R+A-4 := by omega

theorem shifted_gaps (R A : Int) :
    (4*R+A-3)+R = (5*R+A-4)+1 ∧ (2*R+A-1)+R = 3*R+A-1 ∧
      (A+1)+R = R+A+1 := by omega

theorem signed_counts (R A : Int) :
    let m := 2*R-3+A
    let up := A + 2*(R-2)
    let down := 2*(R-3) + (A+1)
    up + 1 = m ∧ down + 2 = m ∧ up + down + 6 = 2*m+3 := by
  dsimp; omega

#print axioms endpoints
#print axioms ordered_intervals
#print axioms shifted_gaps
#print axioms signed_counts
end ProofBridge.MidpointK3
