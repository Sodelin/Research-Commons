import BernsteinLeafMinimum2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinDepthBudget2130

theorem pow_ge (n : Nat) : (n:Int)+1 ≤ (2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ]
    omega

/-- Find the first exponent in the finite search cap with target < 2^n. -/
def search (target : Int) : Nat → Nat
  | 0 => 0
  | n+1 => if (2:Int)^n ≤ target then n+1 else search target n

theorem search_pass {t : Int} (n : Nat) (H : t < (2:Int)^n) :
    t < (2:Int)^(search t n) := by
  induction n with
  | zero => exact H
  | succ n ih =>
    unfold search
    split
    · exact H
    · exact ih (Int.lt_of_not_ge (by assumption))

theorem search_le {t : Int} (n : Nat) : search t n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold search
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le ih

theorem grow (j k : Nat) : (2:Int)^j≤(2:Int)^(j+k) := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    change (2:Int)^j≤(2:Int)^((j+k)+1)
    rw [Int.pow_succ]
    have P : 0<(2:Int)^(j+k) := Int.pow_pos (by decide)
    omega

theorem search_least {t : Int} (n j : Nat) (J : j≤n) (H : t < (2:Int)^j) :
    search t n ≤ j := by
  induction n with
  | zero =>
    change 0 ≤ j; omega
  | succ n ih =>
    unfold search
    split
    · next A =>
      by_cases B : j≤n
      · have E : (2:Int)^j≤(2:Int)^n := by simpa only [Nat.add_sub_of_le B] using grow j (n-j)
        omega
      · omega
    · next A =>
      by_cases B : j≤n
      · exact ih B
      · exact Nat.le_trans (search_le n) (by omega)

/-- The denominator of the normalized lower margin is q, and m is its positive numerator. -/
def depth (d : Nat) (D q m : Int) : Nat :=
  let t := ((d:Int)*D*q)/m
  search t t.natAbs

theorem bound (d : Nat) (D q m : Int) (M : 0<m) :
    (d:Int)*D*q < m*(2:Int)^(depth d D q m) := by
  let t := ((d:Int)*D*q)/m
  have L : t ≤ (t.natAbs:Int) := Int.le_natAbs
  have T : t < (2:Int)^t.natAbs := by have := pow_ge t.natAbs; omega
  have H := search_pass t.natAbs T
  change ((d:Int)*D*q)/m < (2:Int)^(depth d D q m) at H
  simpa only [Int.mul_comm m] using (Int.ediv_lt_iff_lt_mul M).mp H

#print axioms bound
#print axioms search_least
end CoefficientPole.BernsteinDepthBudget2130
