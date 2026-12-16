import RationalResidualGrowth0110
import ScaledWeightedDecay0150
set_option autoImplicit false
namespace CoefficientPole.TaylorDerivativeCoefficientBound0150
open ModulusZone (Value)
open MovingWindow (atom)
open HigherQuotientRemainder0050 (head residual coefficient)
open FiniteIntervalBounds (Bounded bounded_mul)
open RationalResidualGrowth0110 (Mass nonneg)
open RationalShiftFactor0000 (power)
open RationalProgram (Away inv)
open SquarefreeGuardTransfer (mag)
local notation "M" => RealLinear.mul

private theorem widen {J N : Int} {x : Value} (E : J≤N) (H : Bounded J x) : Bounded N x := by
  have P := Int.le_of_lt x.pos
  obtain ⟨L,U⟩ := H
  change -N*x.d≤x.v*1 ∧ x.v*1≤N*x.d
  change -J*x.d≤x.v*1 at L
  change x.v*1≤J*x.d at U
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.neg_le_neg E) P) L,
    Int.le_trans U (Int.mul_le_mul_of_nonneg_right E P)⟩

private theorem leadBound {A : List Value} {L : Int} (H : Mass A L) : Bounded L (head A) := by
  cases H with
  | nil => constructor <;> exact Int.le_refl 0
  | cons c t u => exact widen (by have Z := nonneg u; omega) t

private theorem powerAway {s : Int} {v : Value} (P : 0<s) (G : Away s v) (j : Nat) :
    Away (s^j) (power v j) := by
  induction j with
  | zero => exact .inl (Int.le_refl 1)
  | succ j IH =>
    rw [Int.pow_succ]
    exact SquarefreeGuardTransfer.away_product (Int.pow_pos P) P IH G |>.elim
      (fun H => .inl (by
        change (power v j).d*v.d≤s^j*s*((power v j).v*v.v) at H
        change v.d*(power v j).d≤s^j*s*(v.v*(power v j).v)
        simpa only [Int.mul_comm] using H))
      (fun H => .inr (by
        change (power v j).d*v.d≤s^j*s*(-((power v j).v*v.v)) at H
        change v.d*(power v j).d≤s^j*s*(-(v.v*(power v j).v))
        simpa only [Int.mul_comm] using H))

theorem coefficientBound (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (Bmass : Mass B N) (Amass : Mass A L) (j : Nat) :
    Bounded ((L*s)*(N*s)^j) (coefficient B A j) := by
  obtain ⟨r,R,E⟩ := RationalResidualGrowth0110.growth Bmass Amass j
  have Q := widen E (leadBound R)
  have P := powerAway S G (j+1)
  have S1 : 0<s^(j+1) := Int.pow_pos S
  have T := RationalProgram.inv_box S1 P
  have U := bounded_mul (Int.mul_nonneg (Int.pow_nonneg (nonneg Bmass)) (nonneg Amass))
    (Int.le_of_lt S1) Q T
  have powerBase (i : Nat) : (N*s)^i=N^i*s^i := by
    induction i with
    | zero => rfl
    | succ i I => rw [Int.pow_succ,I,Int.pow_succ N,Int.pow_succ s]; ac_rfl
  unfold coefficient
  rw [powerBase,show (L*s)*(N^j*s^j)=(N^j*L)*s^(j+1) by rw [Int.pow_succ]; ac_rfl]
  exact U

/-- The derivative coefficient (j+1)c_(j+1) has a linear-geometric
    majorant before multiplication by the displacement power. -/
theorem weightedCoefficientBound (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (Bmass : Mass B N) (Amass : Mass A L) (j : Nat) :
    Bounded (((L*s*(N*s))*(Int.ofNat j+1))*(N*s)^j)
      (M (coefficient B A (j+1)) (atom (Int.ofNat j+1))) := by
  let t : Int := Int.ofNat j+1
  have T : 0≤t := Int.add_nonneg (Int.ofNat_zero_le _) (by decide)
  have U : Bounded t (atom t) := by
    constructor
    · change -t*1≤t*1
      rw [Int.mul_one,Int.mul_one]
      exact Int.le_trans (Int.neg_nonpos_of_nonneg T) T
    · exact Int.le_refl _
  have P := coefficientBound B A S G Bmass Amass (j+1)
  have P0 : 0≤(L*s)*(N*s)^(j+1) := Int.mul_nonneg (Int.mul_nonneg (nonneg Amass) (Int.le_of_lt S))
    (Int.pow_nonneg (Int.mul_nonneg (nonneg Bmass) (Int.le_of_lt S)))
  have W := bounded_mul P0 T P U
  rw [show (L*s*(N*s)*t)*(N*s)^j=((L*s)*(N*s)^(j+1))*t by rw [Int.pow_succ]; ac_rfl]
  exact W

#print axioms coefficientBound
#print axioms weightedCoefficientBound
end CoefficientPole.TaylorDerivativeCoefficientBound0150
