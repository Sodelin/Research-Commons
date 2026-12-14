import Lean
import PairArithmetic
set_option autoImplicit false
namespace FiniteFTC
open PairArithmetic
def roll (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => roll f n + f n

theorem split (f : Nat → Int) (m n : Nat) :
    roll f (m+n) = roll f m + roll (fun i => f (m+i)) n := by
  induction n with
  | zero => exact (Int.add_zero _).symm
  | succ n ih => rw [Nat.add_succ, roll, roll, ih, asc]

theorem telescope (F : Nat → Int) (n : Nat) :
    roll (fun i => F (i+1)-F i) n = F n-F 0 := by
  induction n with
  | zero => exact (diag _).symm
  | succ n ih => rw [roll, ih, close]

theorem sum_band (L U : Int) (f w : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*w i ≤ f i ∧ f i ≤ U*w i) :
    L*roll w n≤roll f n ∧ roll f n≤U*roll w n := by
  induction n with
  | zero =>
    rw [roll,roll,Int.mul_zero,Int.mul_zero]
    exact ⟨Int.NonNeg.mk 0,Int.NonNeg.mk 0⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i h => bounds i (Nat.lt_succ_of_lt h))
    obtain ⟨c,d⟩ := bounds n (Nat.lt_succ_self n)
    rw [roll,roll,distribute,distribute]
    exact ⟨orderJoin a c, orderJoin b d⟩

-- If each local increment fits its slope band, the whole endpoint
-- increment fits the same band, with no rounded quotient.
theorem endpoint_band (L U : Int) (F x : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*(x (i+1)-x i) ≤ F (i+1)-F i ∧
                         F (i+1)-F i ≤ U*(x (i+1)-x i)) :
    L*(x n-x 0)≤F n-F 0 ∧ F n-F 0≤U*(x n-x 0) := by
  have h := sum_band L U (fun i => F (i+1)-F i) (fun i => x (i+1)-x i) n bounds
  rw [telescope F n, telescope x n] at h
  exact h

-- Each local sum approximates an increment by a per-unit error.
-- The exact total error is itself the telescope of residuals.
theorem residual (L U : Int) (F x f : Nat → Int) (n : Nat)
    (bounds : ∀ i, i<n → L*(x (i+1)-x i) ≤ F (i+1)-F i-f i ∧
                         F (i+1)-F i-f i ≤ U*(x (i+1)-x i)) :
    L*(x n-x 0)≤F n-F 0-roll f n ∧ F n-F 0-roll f n≤U*(x n-x 0) := by
  have eq (k : Nat) : roll (fun i => F (i+1)-F i-f i) k = F k-F 0-roll f k := by
    induction k with
    | zero => rw [roll,roll,diag]; rfl
    | succ n ih => rw [roll, roll, ih, subJoin, close]
  have h := sum_band L U (fun i => F (i+1)-F i-f i) (fun i => x (i+1)-x i) n bounds
  rw [eq n, telescope x n] at h
  exact h

#print axioms split
#print axioms telescope
#print axioms sum_band
#print axioms endpoint_band
#print axioms residual
end FiniteFTC
