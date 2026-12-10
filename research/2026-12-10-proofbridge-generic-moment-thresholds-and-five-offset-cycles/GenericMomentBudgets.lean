import Lean

namespace GenericMomentBudgets

/-- Degree zero has one row; degree k positive supplies at most k+1
    independent homogeneous binary forms and no more than the ray count. -/
def count (r : Nat) : Nat → Nat
  | 0 => min r 1
  | d + 1 => count r d + min r (d+2)

theorem countTwo (d : Nat) : count 2 d = 2*d+1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [count, ih, Nat.min_eq_left (by omega : 2 ≤ d+2)]
    omega

theorem countThree (d : Nat) (hd : 1 ≤ d) : count 3 d = 3*d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => decide
    | succ e =>
      rw [count, ih (by omega), Nat.min_eq_left (by omega : 3 ≤ e+1+2)]
      omega

theorem countFour (d : Nat) (hd : 2 ≤ d) : count 4 d + 2 = 4*d := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => omega
    | succ e =>
      cases e with
      | zero => decide
      | succ f =>
        have h : count 4 (f+2) + 2 = 4*(f+2) := ih (by omega)
        rw [count, Nat.min_eq_left (by omega : 4 ≤ f+1+1+2)]
        omega

theorem twoBudget (n d : Nat) :
    2*n ≤ count 2 d ↔ n ≤ d := by
  rw [countTwo]
  omega

theorem threeBudget (n d : Nat) (hd : 1 ≤ d) :
    2*n ≤ count 3 d ↔ (2*n+2)/3 ≤ d := by
  rw [countThree d hd]
  omega

theorem fourBudget (n d : Nat) (hd : 2 ≤ d) :
    2*n ≤ count 4 d ↔ (n+2)/2 ≤ d := by
  have h := countFour d hd
  omega

-- These algebraic counts do not assert the listed ranks are achieved.
#print axioms twoBudget
#print axioms threeBudget
#print axioms fourBudget
end GenericMomentBudgets
