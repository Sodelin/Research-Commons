import Lean

namespace CauchyInverseCore

def precision (B n : Nat) : Nat := 4 * B * B * (n + 1) + 1

theorem precision_window (B n : Nat) : (4 * B * B) * n ≤ precision B n :=
  Nat.le_trans (Nat.mul_le_mul_left (4 * B * B) (Nat.le_succ n))
    (Nat.le_succ ((4 * B * B) * (n + 1)))

theorem precision_positive_lower {B : Nat} (hB : 0 < B) (n : Nat) :
    4 * B ≤ precision B n := by
  have h1 : 1 ≤ B := hB
  have h2 : 1 ≤ n + 1 := Nat.succ_pos n
  calc
    4 * B = (4 * B) * (1 * 1) := by simp
    _ ≤ (4 * B) * (B * (n + 1)) :=
      Nat.mul_le_mul_left (4 * B) (Nat.mul_le_mul h1 h2)
    _ = (4 * B * B) * (n + 1) := by simp only [Nat.mul_assoc]
    _ ≤ precision B n := Nat.le_succ _

theorem reciprocal_error {B n m d a b u v : Nat} (hB : 0 < B)
    (hm : (4 * B * B) * n ≤ m)
    (hClose : m * d ≤ b * v)
    (hFirst : b ≤ (2 * B) * a)
    (hSecond : v ≤ (2 * B) * u) : n * d ≤ a * u := by
  have h0 : (4 * B * B) * (n * d) ≤ m * d := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right d hm
  have hLast : b * v ≤ (4 * B * B) * (a * u) := by
    have h := Nat.mul_le_mul hFirst hSecond
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
      show 4 = 2 * 2 from rfl] using h
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans h0 (Nat.le_trans hClose hLast))
    (Nat.mul_pos (Nat.mul_pos (by decide) hB) hB)

theorem lower_interval {A B m a b : Nat} (hA : 0 < A)
    (hm : 4 * B ≤ m)
    (hLower : m * A * b ≤ (m * a + b) * B) :
    m * b + (2 * B) * b ≤ (2 * B) * (m * a) := by
  have h1 : m * b ≤ m * A * b := by
    have h : 1 ≤ A := hA
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_right b (Nat.mul_le_mul_left m h)
  have h2 : m * b ≤ (m * a + b) * B := Nat.le_trans h1 hLower
  have h3 : 2 * (m * b) ≤ (2 * B) * (m * a) + (2 * B) * b := by
    simpa [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using Nat.mul_le_mul_left 2 h2
  have h4 : (4 * B) * b ≤ m * b := Nat.mul_le_mul_right b hm
  have h5 : (4 * B) * b = (2 * B) * b + (2 * B) * b := by
    calc
      (4 * B) * b = ((2 + 2) * B) * b := rfl
      _ = (2 * B + 2 * B) * b := by rw [Nat.add_mul]
      _ = (2 * B) * b + (2 * B) * b := Nat.add_mul _ _ _
  have h6 : 2 * (m * b) = m * b + m * b := by
    rw [show 2 = 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have h7 : m * b + (4 * B) * b ≤ m * b + m * b :=
    Nat.add_le_add_left h4 (m * b)
  rw [← h6] at h7
  have h8 := Nat.le_trans h7 h3
  rw [h5, ← Nat.add_assoc] at h8
  exact Nat.le_of_add_le_add_right h8

theorem cleared_error_at_precision {B n d a b u v : Nat} (hB : 0 < B)
    (hClose : precision B n * d ≤ b * v)
    (hFirst : b ≤ (2 * B) * a)
    (hSecond : v ≤ (2 * B) * u) : n * d ≤ a * u :=
  reciprocal_error hB (precision_window B n) hClose hFirst hSecond

#print axioms precision_positive_lower
#print axioms reciprocal_error
#print axioms lower_interval
#print axioms cleared_error_at_precision

def determinant (a b u v : Nat) : Nat :=
  (a * v - u * b) + (u * b - a * v)

theorem determinant_left (a b u v : Nat) : a * v ≤ u * b + determinant a b u v := by
  by_cases h : u * b ≤ a * v
  · unfold determinant
    calc
      a * v = (a * v - u * b) + u * b := (Nat.sub_add_cancel h).symm
      _ ≤ ((a * v - u * b) + (u * b - a * v)) + u * b :=
        Nat.add_le_add_right (Nat.le_add_right _ _) _
      _ = u * b + ((a * v - u * b) + (u * b - a * v)) := Nat.add_comm _ _
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) (Nat.le_add_right _ _)

theorem determinant_inverts (a b u v : Nat) :
    determinant b a v u = determinant a b u v := by
  simp [determinant, Nat.mul_comm, Nat.add_comm]

theorem lower_at_close {B m a b u v g : Nat} (hm : 0 < m) (hb : 0 < b)
    (hI : m * b + (2 * B) * b ≤ (2 * B) * (m * a))
    (hDir : a * v ≤ u * b + g)
    (hClose : m * g ≤ b * v) : v ≤ (2 * B) * u := by
  have h1 : m * (a * v) ≤ m * (u * b) + b * v := by
    have h := Nat.mul_le_mul_left m hDir
    rw [Nat.mul_add] at h
    exact Nat.le_trans h (Nat.add_le_add_left hClose _)
  have h2 : m * (b * v) + (2 * B) * (b * v) ≤ (2 * B) * (m * (a * v)) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right v hI
  have h3 : (2 * B) * (m * (a * v)) ≤
      (2 * B) * (m * (u * b)) + (2 * B) * (b * v) := by
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left (2 * B) h1
  have h4 : m * (b * v) ≤ (2 * B) * (m * (u * b)) :=
    Nat.le_of_add_le_add_right (Nat.le_trans h2 h3)
  have h5 : (m * b) * v ≤ (m * b) * ((2 * B) * u) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h4
  exact Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos hm hb)

theorem rational_reciprocal_in_one_box {A B n a b u v : Nat}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hLower : precision B n * A * b ≤ (precision B n * a + b) * B)
    (hClose : precision B n * determinant a b u v ≤ b * v) :
    n * determinant b a v u ≤ a * u := by
  let m := precision B n
  have hm : 0 < m := Nat.zero_lt_succ _
  have hI : m * b + (2 * B) * b ≤ (2 * B) * (m * a) :=
    lower_interval hA (precision_positive_lower hB n) hLower
  have hF : b ≤ (2 * B) * a := by
    have h0 : m * b ≤ (2 * B) * (m * a) :=
      Nat.le_trans (Nat.le_add_right _ _) hI
    have h1 : m * b ≤ m * ((2 * B) * a) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h0
    exact Nat.le_of_mul_le_mul_left h1 hm
  have hS : v ≤ (2 * B) * u :=
    lower_at_close hm hb hI (determinant_left a b u v) hClose
  rw [determinant_inverts]
  exact cleared_error_at_precision hB hClose hF hS

#print axioms determinant_inverts
#print axioms lower_at_close
#print axioms rational_reciprocal_in_one_box

end CauchyInverseCore
