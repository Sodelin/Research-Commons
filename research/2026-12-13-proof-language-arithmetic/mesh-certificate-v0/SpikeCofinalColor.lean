import SpikeBallot

namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

def CofinalColor (s : Nat → Bool) (v : Bool) := ∀ n, ∃ j, n ≤ j ∧ s j = v
def TwoColors := ∀ s, CofinalColor s true ∨ CofinalColor s false

theorem colors_of_matrix (m : Principle) : TwoColors := by
  intro s
  cases m (fun i j => s (i+j)) with
  | inl h =>
    left
    intro n
    obtain ⟨j, hj⟩ := h n
    exact ⟨n+j, Nat.le_add_right n j, hj⟩
  | inr h =>
    right
    intro n
    obtain ⟨i,j,hj,e⟩ := h n
    exact ⟨i+j, Nat.le_trans hj (Nat.le_add_left j i), e⟩

variable (b : Nat → Nat → Bool)

def cursor : Nat → Nat
  | 0 => 0
  | j+1 => if b (cursor j) j then cursor j + 1 else cursor j

theorem cursor_mono {n m : Nat} (h : n ≤ m) : cursor b n ≤ cursor b m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [cursor]
    split
    · exact Nat.le.step ih
    · exact ih

theorem visited (i j : Nat) (h : i < cursor b j) : ∃ k, b i k = true := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i h)
  | succ j ih =>
    rw [cursor] at h
    split at h
    · rename_i e
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl h' => exact ⟨j, h'.symm ▸ e⟩
      | inr h' => exact ih h'
    · exact ih h

theorem cursor_high (u : CofinalColor (fun j => b (cursor b j) j) true)
    (n : Nat) : ∃ j, n ≤ cursor b j := by
  induction n with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨j,e,r⟩ := u t
    refine ⟨j+1, ?_⟩
    rw [cursor, if_pos r]
    exact Nat.succ_le_succ (Nat.le_trans h (cursor_mono b e))

theorem matrix_of_colors (c : TwoColors) : Principle := by
  intro a
  cases c (fun j => a (cursor a j) j) with
  | inl h =>
    left
    intro i
    obtain ⟨j,hj⟩ := cursor_high a h (i+1)
    exact visited a i j hj
  | inr h =>
    right
    intro n
    obtain ⟨j,hj,e⟩ := h n
    exact ⟨cursor a j,j,hj,e⟩

theorem matrix_iff_colors : Principle ↔ TwoColors := ⟨colors_of_matrix, matrix_of_colors⟩
theorem global_iff_colors : Promote ↔ TwoColors := global_iff.trans matrix_iff_colors
theorem single_iff_colors : Global relay2 ↔ TwoColors := single_iff.trans matrix_iff_colors

#print axioms colors_of_matrix
#print axioms cursor_mono
#print axioms visited
#print axioms cursor_high
#print axioms matrix_of_colors
#print axioms matrix_iff_colors
#print axioms global_iff_colors
#print axioms single_iff_colors

end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

