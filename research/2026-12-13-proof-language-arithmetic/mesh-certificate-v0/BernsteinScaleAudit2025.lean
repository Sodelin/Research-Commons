import NonunitWindowAudit2020
set_option autoImplicit false
namespace CoefficientPole.BernsteinScaleAudit
open BernsteinMidpoint2005 (Controls check left right)
open BernsteinRecursive2010 (run)

def scaled (k : Int) (c : Controls) : Controls :=
  (k*c.1,k*c.2.1,k*c.2.2)

theorem check_scaled {k : Int} (K : 0<k) (m : Int) (c : Controls) :
    check (k*m) (scaled k c) = check m c := by
  unfold check scaled
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨A,B,C⟩
    exact ⟨Int.le_of_mul_le_mul_left A K,Int.le_of_mul_le_mul_left B K,Int.le_of_mul_le_mul_left C K⟩
  · rintro ⟨A,B,C⟩
    exact ⟨Int.mul_le_mul_of_nonneg_left A (Int.le_of_lt K),
      Int.mul_le_mul_of_nonneg_left B (Int.le_of_lt K),Int.mul_le_mul_of_nonneg_left C (Int.le_of_lt K)⟩

theorem left_scaled (k : Int) (c : Controls) :
    left (scaled k c)=scaled k (left c) := by
  simp only [left,scaled,Int.mul_add]
theorem right_scaled (k : Int) (c : Controls) :
    right (scaled k c)=scaled k (right c) := by
  simp only [right,scaled,Int.mul_add]

theorem run_scaled {k : Int} (K : 0<k) (depth : Nat) (m : Int) (c : Controls) :
    run (k*m) (scaled k c) depth = run m c depth := by
  induction depth generalizing m c with
  | zero => exact check_scaled K m c
  | succ n I =>
    simp only [run,check_scaled K,left_scaled,right_scaled]
    rw [show 4*(k*m)=k*(4*m) by ac_rfl,I,I]

open NonunitWindowAudit (a b a' b' atWindow)
theorem positive_alias :
    atWindow a' b' 1 = scaled 16 (atWindow a b 1) := rfl

/-- An unadjusted absolute reserve of 649 shifts the test when only the encoding changes. -/
theorem mismatch :
    run 649 (atWindow a b 1) 1 = false ∧
    run 649 (atWindow a' b' 1) 1 = true ∧
    run (16*649) (atWindow a' b' 1) 1 = false :=
  ⟨rfl,rfl,rfl⟩

#print axioms check_scaled
#print axioms run_scaled
#print axioms mismatch
end CoefficientPole.BernsteinScaleAudit
