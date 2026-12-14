import EllipseChord
set_option autoImplicit false

namespace EllipseGuard
open EllipseChord

def W (a b d t e u : Int) :=
  sq b*(Z d t*Z e u)+(sq a-sq b)*sq (skew d t e u)

theorem nn (x : Int) : 0 ≤ sq x := by
  by_cases p : 0 ≤ x
  · exact Int.mul_nonneg p p
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x ≤ 0)

theorem bounds {a b : Int} (hb : 0 ≤ b) (ha : b ≤ a) (d t e u : Int) :
    sq b*(Z d t*Z e u) ≤ W a b d t e u ∧
    W a b d t e u ≤ sq a*(Z d t*Z e u) := by
  have le : sq b ≤ sq a := Int.le_trans (Int.mul_le_mul_of_nonneg_left ha hb) (Int.mul_le_mul_of_nonneg_right ha (by omega))
  have g := Int.mul_nonneg (show 0 ≤ sq a-sq b by omega) (nn (skew d t e u))
  have h := Int.mul_nonneg (show 0 ≤ sq a-sq b by omega) (nn (along d t e u))
  unfold W
  rw [←EllipseChord.split]
  rw [Int.sub_mul] at g h
  simp only [Int.mul_add,Int.sub_mul]
  constructor <;> omega

-- Initial chord at 0 and 1/n: the exact excess over the floor b² is
-- (a²-b²)/(n²+1), with both endpoints in the first quadrant.
theorem first (a b n : Int) :
    gap 1 0 n 1 = 1 ∧ Z 1 0*Z n 1=sq n+1 ∧
    W a b 1 0 n 1 = sq b*sq n + sq a := by
  simp only [W,Z,skew,gap,sq,Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,
    Int.mul_add,Int.add_zero,Int.zero_add]
  exact ⟨rfl, trivial, by omega⟩

-- Any proposed uniform lower bound C/D above b² fails on an arbitrarily
-- fine *nonconstant* first chord. For b=0, take any C,D>0.
theorem sharp (a b C D K : Int) (h : D*sq b < C) :
    ∃ n : Int, 0<n ∧ K<n ∧ gap 1 0 n 1 = 1 ∧
      D*W a b 1 0 n 1 < C*(Z 1 0*Z n 1) := by
  let n := max 1 (max (K+1) (D*sq a-C+1))
  have hn : 1 ≤ n := by unfold n; omega
  have u := Int.mul_le_mul_of_nonneg_left hn (show 0≤n by omega)
  rw [Int.mul_one] at u
  have l : n ≤ sq n := u
  have m := Int.mul_le_mul_of_nonneg_right (show D*sq b+1 ≤ C by omega) (nn n)
  rw [Int.add_mul,Int.one_mul] at m
  obtain ⟨g,z,e⟩ := first a b n
  refine ⟨n,by omega,by unfold n; omega,g,?_⟩
  rw [e,z,Int.mul_add,Int.mul_add,Int.mul_one,←Int.mul_assoc D]
  have v : D*sq a-C < n := by unfold n; omega
  omega

-- One-sided rational root error does not require a positive floor.
theorem root_guard {x y : Int} (hy : 0 ≤ y) (h : y ≤ x) :
    sq (x-y) ≤ sq x - sq y := by
  have q := Int.mul_le_mul_of_nonneg_right h hy
  simp only [sq, Int.mul_sub, Int.sub_mul, Int.mul_comm y x]
  omega

-- A linear error transfer instead needs the floor, losing 2*b.
theorem linear_guard {x y b : Int} (h : y ≤ x) (lo : b ≤ y) :
    (b+b)*(x-y) ≤ sq x - sq y := by
  have q := Int.mul_le_mul_of_nonneg_right (show b+b ≤ x+y by omega) (show 0≤x-y by omega)
  have eq : (x+y)*(x-y) = sq x - sq y := by
    simp only [sq, Int.mul_sub, Int.add_mul, Int.mul_comm y x]
    omega
  rwa [eq] at q

#print axioms root_guard
#print axioms linear_guard
#print axioms bounds
#print axioms first
#print axioms sharp
end EllipseGuard
