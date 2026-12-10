import Std

namespace SimplexHeightPowerSums

def squareSum : List Int → Int
  | [] => 0
  | x :: xs => x*x + squareSum xs

def cubeSum : List Int → Int
  | [] => 0
  | x :: xs => x*x*x + cubeSum xs

theorem mul_self_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h : x ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem squareSum_nonnegative (xs : List Int) : 0 ≤ squareSum xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Int.add_nonneg (mul_self_nonneg x) ih

theorem memberSquare_le_squareSum (x : Int) (xs : List Int)
    (hx : x ∈ xs) : x*x ≤ squareSum xs := by
  induction xs with
  | nil => simp at hx
  | cons y xs ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      have a := squareSum_nonnegative xs
      simp only [squareSum]
      omega
    · have a := ih h
      have b := mul_self_nonneg y
      simp only [squareSum]
      omega

theorem cube_le_bound_square (x b : Int) (hx : x ≤ b) :
    x*x*x ≤ b*(x*x) := by
  calc
    x*x*x = x*(x*x) := Int.mul_comm (x*x) x
    _ ≤ b*(x*x) := Int.mul_le_mul_of_nonneg_right hx (mul_self_nonneg x)

theorem cubeSum_le_bound_squareSum (b : Int) (xs : List Int)
    (h : ∀ x ∈ xs, x ≤ b) : cubeSum xs ≤ b * squareSum xs := by
  induction xs with
  | nil => simp [cubeSum, squareSum]
  | cons x xs ih =>
    have hx : x ≤ b := h x (by simp)
    have htail : ∀ y ∈ xs, y ≤ b := fun y hy => h y (by simp [hy])
    simp only [cubeSum, squareSum, Int.mul_add]
    exact Int.add_le_add (cube_le_bound_square x b hx) (ih htail)

theorem remainingSquares (b : Int) (xs : List Int) :
    squareSum (b :: xs) - b*b = squareSum xs := by
  simp only [squareSum]
  omega

#print axioms cubeSum_le_bound_squareSum
#print axioms memberSquare_le_squareSum
end SimplexHeightPowerSums
