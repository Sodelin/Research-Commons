import Lean
namespace PowerTail

/-- Once the lower-bound base dominates, a strict weighted power gap propagates. -/
theorem strictTail {a b m n : Nat} (hab : a ≤ b) (hb : 0 < b)
    (h : m * a ^ n < b ^ n) (j : Nat) :
    m * a ^ (n+j) < b ^ (n+j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hab) (Nat.mul_lt_mul_of_pos_right ih hb)

theorem weightedTail {a b m k n : Nat} (hab : a ≤ b) (hb : 0 < b)
    (h : m * a ^ n < k * b ^ n) (j : Nat) :
    m * a ^ (n+j) < k * b ^ (n+j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hab) (Nat.mul_lt_mul_of_pos_right ih hb)

/-- This checks only the certified uniform-angle scalar majorant, not the site array. -/
theorem certifiedAngularTail (j : Nat) :
    20801934553136801926 * 24576096 ^ (456+j) <
    338218833427125592 * 24799902 ^ (456+j) := by
  apply weightedTail <;> decide +kernel

theorem canonicalAngularLower (j : Nat) :
    4 * 448004 ^ (36+j) < 511998 ^ (36+j) := by
  apply strictTail <;> decide +kernel

#print axioms weightedTail
#print axioms certifiedAngularTail
#print axioms canonicalAngularLower
end PowerTail
