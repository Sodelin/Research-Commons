import BernsteinMidpoint2005
set_option autoImplicit false
namespace CoefficientPole.BernsteinRecursive2010
open CoefficientPole.BernsteinMidpoint2005

/-- A rejected bounded run makes no root or sign assertion. -/
def run (m : Int) (c : Controls) : Nat → Bool
  | 0 => check m c
  | n+1 => check m c || (run (4*m) (left c) n && run (4*m) (right c) n)

def Margin (m : Int) (c : Controls) : Prop :=
    ∀ u v : Int, 0≤u → 0≤v → m*(u+v)*(u+v) ≤ p c u v

theorem checked (m : Int) (c : Controls) (H : check m c=true) : Margin m c := by
  simp only [check,decide_eq_true_eq] at H
  exact fun _ _ U V => BernsteinMidpoint2005.lower c U V H.1 H.2.1 H.2.2

theorem children (c : Controls) (m : Int)
    (L : Margin (4*m) (left c)) (R : Margin (4*m) (right c)) : Margin m c := by
  intro u v U V
  have E : (4*m)*(u+v)*(u+v)=4*(m*(u+v)*(u+v)) := by simp only [Int.mul_assoc]
  have D : p c (u+u) (v+v) =
      p c u v + p c u v + p c u v + p c u v := by
    simp only [p,Int.add_mul,Int.mul_add]
    ac_rfl
  by_cases h : v≤u
  · have S := L (u-v) (v+v) (by omega) (by omega)
    rw [left_eval,show u-v+(v+v)=u+v by omega,
      show u-v+(u-v)+(v+v)=u+u by omega,D,E] at S
    omega
  · have S := R (u+u) (v-u) (by omega) (by omega)
    rw [right_eval,show u+u+(v-u)=u+v by omega,
      show u+v+(v-u)=v+v by omega,D,E] at S
    omega

theorem sound (n : Nat) {m : Int} {c : Controls} (H : run m c n=true) : Margin m c := by
  induction n generalizing m c with
  | zero => exact checked m c H
  | succ n ih =>
    simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with K | ⟨L,R⟩
    · exact checked m c K
    · exact children c m (ih L) (ih R)

theorem persists (n : Nat) {m : Int} {c : Controls} (H : run m c n=true) :
    run m c (n+1)=true := by
  induction n generalizing m c with
  | zero => simp only [run] at H ⊢; simp [H]
  | succ n ih =>
    change (check m c || (run (4*m) (left c) n && run (4*m) (right c) n)) = true at H
    change (check m c || (run (4*m) (left c) (n+1) && run (4*m) (right c) (n+1))) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true] at H ⊢
    rcases H with K | ⟨L,R⟩
    · exact .inl K
    · exact .inr ⟨ih L,ih R⟩

/-- Controls of (x-1/4)^2+2^-20, with stock 2^20. -/
def offCenter : Controls := (65537,-196607,589825)
example : run 1 offCenter 1 = false := by decide
example : run 1 offCenter 2 = true := by decide
theorem offCenterMargin : Margin 1 offCenter := sound 2 (by decide)

#eval (run 1 offCenter 1, run 1 offCenter 2)
#print axioms sound
#print axioms persists
#print axioms offCenterMargin
end CoefficientPole.BernsteinRecursive2010
