import Std

namespace QuarterRay

def bound (m : Nat) : Nat := (15*m-3)/4

def expected (m : Nat) : Nat :=
  bound m + (if m%4=2 ∨ m=3 then 1 else 0)

theorem bound_pump (m : Nat) (hm : 1 ≤ m) :
    bound (m+4) = bound m + 15 := by
  unfold bound
  omega

theorem exact_template_pump (m : Nat) (hm : 4 ≤ m) :
    expected (m+4) = expected m + 15 := by
  have hbase := bound_pump m (by omega)
  have hmod : (m+4)%4 = m%4 := by omega
  have hl : m+4 ≠ 3 := by omega
  have hr : m ≠ 3 := by omega
  simp [expected, hbase, hmod, hl, hr]
  omega

theorem bases :
    expected 1 = 3 ∧ expected 2 = 7 ∧ expected 3 = 11 ∧
    expected 4 = 14 ∧ expected 5 = 18 ∧ expected 6 = 22 ∧ expected 7 = 25 := by decide

#print axioms exact_template_pump
#print axioms bases
end QuarterRay

