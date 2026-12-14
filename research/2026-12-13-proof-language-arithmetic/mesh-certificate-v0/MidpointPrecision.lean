import Init
set_option autoImplicit false
namespace MidpointPrecision
def parts (required capacity : Nat) : Nat := (required-1)/capacity+1

theorem parts_exact (required capacity n : Nat) (hc : 0<capacity) :
    parts required capacity≤n ↔ 0<n ∧ required≤n*capacity := by
  change ((required-1)/capacity).succ≤n ↔ _
  rw [Nat.succ_le,Nat.div_lt_iff_lt_mul hc]
  constructor
  · intro h
    have np : 0<n := by
      cases n with
      | zero => simp at h
      | succ n => exact Nat.zero_lt_succ n
    refine ⟨np,?_⟩
    cases required with
    | zero => exact Nat.zero_le _
    | succ a => exact Nat.succ_le.mpr (by simpa only [Nat.succ_sub_one] using h)
  · rintro ⟨np,h⟩
    cases required with
    | zero => exact Nat.mul_pos np hc
    | succ a => simpa only [Nat.succ_sub_one] using (Nat.succ_le.mp h)

def widthTicks (n : Nat) : List Nat := List.replicate n 1
def countWidth : List Nat → Nat
  | [] => 0
  | u::us => u+countWidth us
def countSquares : List Nat → Nat
  | [] => 0
  | u::us => u*u+countSquares us

theorem uniform_width (n : Nat) : countWidth (widthTicks n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [widthTicks,List.replicate_succ,countWidth,show countWidth (List.replicate n 1)=n from ih,Nat.add_comm]
theorem uniform_squares (n : Nat) : countSquares (widthTicks n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [widthTicks,List.replicate_succ,countSquares,show countSquares (List.replicate n 1)=n from ih,Nat.add_comm]

theorem parts_produce (required capacity : Nat) (hc : 0<capacity) :
    let n := parts required capacity
    0<n ∧ required≤n*capacity ∧
      countWidth (widthTicks n)=n ∧ countSquares (widthTicks n)=n := by
  dsimp only
  have ⟨h₁,h₂⟩ := (parts_exact required capacity (parts required capacity) hc).mp (Nat.le_refl _)
  exact ⟨h₁,h₂,uniform_width _,uniform_squares _⟩

theorem tolerance_example : parts 100 4=25 ∧ ¬ (100≤24*4) := by decide
#print axioms parts_exact
#print axioms parts_produce
#print axioms tolerance_example
end MidpointPrecision
