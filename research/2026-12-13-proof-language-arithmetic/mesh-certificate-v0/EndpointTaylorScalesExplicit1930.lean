import EndpointTaylorScales1930
import SignedHornerTaylor1925
set_option autoImplicit false
namespace EndpointTaylorScalesExplicit
open ModulusZone (Value)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open CutAudit (lt)
open GaugeBalls (low high)
open AdjacentSplice (Same)
open CubicCellBudget (width)

open EndpointTaylorScales (eta delta)
abbrev step := EndpointTaylorScales.step

theorem step_bounds {m L C : Int} (M : 0<m) (L0 : 0<L) (C0 : 0≤C) :
    0 < step m L C ∧ 2*m ≤ step m L C ∧ 8*L*C < step m L C := by
  have K : 0 ≤ 4*L*C := Int.mul_nonneg (weak (mulPos (positive 3) L0)) C0
  have E1 : m ≤ m+4*L*C := by simpa only [Int.add_zero] using Int.add_le_add_left K m
  have E2 : m+4*L*C < m+4*L*C+1 := by simpa only [Int.add_zero] using Int.add_lt_add_left (positive 0) (m+4*L*C)
  have A : 0 < m+4*L*C+1 := Int.lt_trans (Int.lt_of_lt_of_le M E1) E2
  have E : (8:Int)*L*C=2*(4*L*C) := by rw [←slide,←slide]; rfl
  unfold step
  rw [E]
  refine ⟨mulPos (positive 1) A,?_,?_⟩
  · exact Int.mul_le_mul_of_nonneg_left (Int.le_trans E1 (weak E2)) (by decide)
  · exact Int.mul_lt_mul_of_pos_left (Int.lt_trans (by simpa only [Int.zero_add] using Int.add_lt_add_right M (4*L*C)) E2) (by decide)

private theorem gap_reserve {m N D g : Int} (M : 0<m) (D0 : 0<D)
    (H : 2*m ≤ N) (G : D ≤ m*g) : D < N*g := by
  have gp := reflectPos M (tri D0 G)
  have A := rightScale gp H
  have B := Int.mul_le_mul_of_nonneg_left G (by decide : 0 ≤ (2:Int))
  rw [←Int.mul_assoc] at B
  have C : D < 2*D := by
    change D < (1+1)*D
    rw [Int.add_mul,Int.one_mul]
    simpa only [Int.add_zero] using Int.add_lt_add_left D0 D
  exact weakStrict (Int.le_refl _) (Int.lt_of_lt_of_le C (Int.le_trans B A))

theorem offsets {a b x : Value} {m N : Int} (M : 0<m) (P : 0<N)
    (H : 2*m ≤ N) (L : Sep m a x) (R : Sep m x b) :
    lt a (low x N P) ∧ lt (high x N P) b := by
  have A := gap_reserve M (mulPos a.pos x.pos) H L
  have B := gap_reserve M (mulPos x.pos b.pos) H R
  change a.v*(N*x.d) < (N*x.v-x.d)*a.d ∧ (N*x.v+x.d)*b.d < b.v*(N*x.d)
  constructor
  · simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at A ⊢
    have Q := Int.add_lt_add_right A (N*(a.v*x.d))
    rw [Int.sub_eq_add_neg,Int.add_assoc,comm (-(N*(a.v*x.d))),inverse,Int.add_zero] at Q
    have Z := Int.add_lt_add_right Q (-(a.d*x.d))
    rwa [comm (a.d*x.d) (N*(a.v*x.d)),Int.add_assoc,inverse,Int.add_zero,←Int.sub_eq_add_neg] at Z
  · simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at B ⊢
    have Q := Int.add_lt_add_right B (N*(x.v*b.d))
    rw [Int.sub_eq_add_neg,Int.add_assoc,comm (-(N*(x.v*b.d))),inverse,Int.add_zero] at Q
    rwa [comm (b.d*x.d)] at Q

theorem offset_width {x : Value} {N : Int} (P : 0<N) :
    Same (width (low x N P) x) (delta N P) ∧ Same (width x (high x N P)) (delta N P) := by
  change (_ * N = 1 * _) ∧ (_ * N = 1 * _)
  dsimp only [width,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,low,high]
  constructor <;> simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.neg_mul,Int.mul_neg,Int.mul_one,Int.mul_sub,
    Int.one_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  · rw [Int.neg_sub,comm (N*(N*(x.v*x.d))),Int.sub_eq_add_neg,Int.add_assoc,comm (-(N*(N*(x.v*x.d)))),inverse,Int.add_zero]
  · rw [comm (N*(N*(x.v*x.d))),Int.add_assoc,inverse,Int.add_zero]

#print axioms step_bounds
#print axioms offsets
#print axioms offset_width
end EndpointTaylorScalesExplicit
