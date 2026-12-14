import EllipseGuard
set_option autoImplicit false

namespace EllipseGuard
open EllipseChord

-- Endpoints 0→1 on the common rational chart. Same cleared weight.
-- Positive-coordinate monotone variation gives upper 17+1=18 on the
-- first quarter arc. Two strict lower bounds on the other exceed 18.
theorem same_chord :
    W 17 1 1 0 1 1 = 290 ∧ W 13 11 1 0 1 1 = 290 ∧
    sq 17 + sq 1 = sq 13 + sq 11 ∧
    Z 2 1 = 5 ∧ X 13 2 1 = 39 ∧ Y 11 2 1 = 44 ∧
    sq (5*10) < sq (5*13 - 39) + sq 44 ∧
    sq (5*8) < sq 39 + sq (5*11 - 44) ∧
    (17:Int)+1 = 10+8 := by decide

-- Arbitrary finite monotone chains, all quantities cleared with a
-- common positive denominator. Each length upper estimate follows
-- from the squared Euclidean test, with no square roots as primitives.
theorem step_upper {x y u : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : sq u ≤ sq x + sq y) : u ≤ x+y := by
  by_cases p : x+y < u
  · have m := Int.mul_nonneg hx hy
    have t := Int.mul_le_mul_of_nonneg_right (show x+y+1 ≤ u by omega)
      (show 0 ≤ x+y+1 by omega)
    have s := Int.mul_le_mul_of_nonneg_left (show x+y+1 ≤ u by omega)
      (show 0 ≤ u by omega)
    have j := Int.le_trans t s
    unfold sq at h
    simp only [Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_comm y x] at j
    omega
  · omega

theorem chain_upper (x y len : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → x (i+1) ≤ x i ∧ y i ≤ y (i+1) ∧
      sq (len (i+1)-len i) ≤ sq (x i - x (i+1)) + sq (y (i+1)-y i)) :
    len n - len 0 ≤ (x 0 - x n) + (y n - y 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have t := ih (fun i hi => h i (by omega))
    obtain ⟨p,q,r⟩ := h n (by omega)
    have u := step_upper (by omega) (by omega) r
    omega

#print axioms same_chord
#print axioms chain_upper
end EllipseGuard
