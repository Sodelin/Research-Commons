import Std

namespace ShearParity

def eval (terms : List (Nat × Int)) (s : Int) : Int :=
  (terms.map (fun (k, c) => c * s^k)).sum

theorem even_power (s : Int) (k : Nat) (hk : k % 2 = 0) :
    (-s)^k = s^k := by
  have pair : ∀ n : Nat, (-s)^(2*n) = s^(2*n) := by
    intro n
    induction n with
    | zero => simp [Int.pow_zero]
    | succ n ih =>
      have he : 2 * (n + 1) = 2*n + 1 + 1 := by omega
      rw [he]
      simp only [Int.pow_succ, ih, Int.mul_assoc, Int.neg_mul_neg]
  have h : k = 2 * (k / 2) := by omega
  exact h.symm ▸ pair (k / 2)

/-- The exact parity step of the opposite-shear moment obstruction. -/
theorem opposite_equal (terms : List (Nat × Int)) (s : Int)
    (h : ∀ t ∈ terms, t.1 % 2 ≠ 0 → t.2 = 0) :
    eval terms (-s) = eval terms s := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    have ht : t.1 % 2 ≠ 0 → t.2 = 0 := h t (by simp)
    have hs : ∀ v ∈ ts, v.1 % 2 ≠ 0 → v.2 = 0 :=
      fun v hv => h v (by simp [hv])
    change t.2 * (-s)^t.1 + eval ts (-s) = t.2 * s^t.1 + eval ts s
    rw [ih hs]
    by_cases he : t.1 % 2 = 0
    · rw [even_power s t.1 he]
    · simp [ht he]

#print axioms opposite_equal
end ShearParity
