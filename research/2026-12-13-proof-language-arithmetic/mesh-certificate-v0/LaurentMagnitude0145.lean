import BoundedPoleError0000
import ScaledPowerBound0100
set_option autoImplicit false
namespace CoefficientPole.LaurentMagnitude0145
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same)
open SquarefreeGuardTransfer (mag away_mag same_mag)
open ScaledPowerBound0100 (magMul)
open RationalProgram (Away)
open FiniteIntervalBounds (Bounded)
open RationalShiftFactor0000 (power)
open OrientedCut (neg)
local notation "M" => RealLinear.mul

/-- e = h*s. Read absolute magnitude as a rational cross inequality. -/
theorem direct {e h s : Value} {n L : Int} (N : 0<n) (A : Away n s)
    (B : Bounded L s) (S : Same e (M h s)) :
    mag h.v*e.d ≤ n*mag e.v*h.d ∧ mag e.v*h.d ≤ L*mag h.v*e.d := by
  refine ⟨?_, BoundedPoleError0000.scaledBound S B⟩
  have E := same_mag S
  change mag e.v*(h.d*s.d)=mag (h.v*s.v)*e.d at E
  rw [magMul] at E
  have AH := Int.mul_le_mul_of_nonneg_left ((away_mag N).mp A) (Int.ofNat_zero_le h.v.natAbs)
  have T := Int.mul_le_mul_of_nonneg_right AH (Int.le_of_lt e.pos)
  apply Int.le_of_mul_le_mul_right _ s.pos
  calc
    (mag h.v*e.d)*s.d = (mag h.v*s.d)*e.d := by ac_rfl
    _ ≤ (mag h.v*(n*mag s.v))*e.d := T
    _ = n*((mag h.v*mag s.v)*e.d) := by ac_rfl
    _ = n*(mag e.v*(h.d*s.d)) := by rw [E]
    _ = (n*mag e.v*h.d)*s.d := by ac_rfl

/-- h*e = s. This is the inverse-scaling bound with no division
    by possibly zero integers in its statement. -/
theorem inverse {e h s : Value} {n L : Int} (N : 0<n) (A : Away n s)
    (B : Bounded L s) (S : Same (M h e) s) :
    h.d*e.d ≤ n*mag e.v*mag h.v ∧ mag e.v*mag h.v ≤ L*h.d*e.d := by
  have E := same_mag S
  change mag (h.v*e.v)*s.d=mag s.v*(h.d*e.d) at E
  rw [magMul] at E
  have P := Int.le_of_lt (Int.mul_pos h.pos e.pos)
  constructor
  · apply Int.le_of_mul_le_mul_right _ s.pos
    calc
      (h.d*e.d)*s.d = s.d*(h.d*e.d) := by ac_rfl
      _ ≤ (n*mag s.v)*(h.d*e.d) := Int.mul_le_mul_of_nonneg_right ((away_mag N).mp A) P
      _ = n*(mag s.v*(h.d*e.d)) := by ac_rfl
      _ = n*((mag h.v*mag e.v)*s.d) := by rw [E]
      _ = (n*mag e.v*mag h.v)*s.d := by ac_rfl
  · apply Int.le_of_mul_le_mul_right _ s.pos
    calc
      (mag e.v*mag h.v)*s.d = (mag h.v*mag e.v)*s.d := by ac_rfl
      _ = mag s.v*(h.d*e.d) := E
      _ ≤ (L*s.d)*(h.d*e.d) := Int.mul_le_mul_of_nonneg_right (BoundedPoleError0000.boundMag B) P
      _ = (L*h.d*e.d)*s.d := by ac_rfl

theorem powerRead (h : Value) (j : Nat) :
    (power h j).v=h.v^j ∧ (power h j).d=h.d^j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j I =>
    change h.v*(power h j).v=h.v^(j+1) ∧ h.d*(power h j).d=h.d^(j+1)
    rw [I.1,I.2]
    simp [Int.pow_succ,Int.mul_comm]

theorem reflectRead (h : Value) (j : Nat) :
    (power (neg h) j).v=(-1:Int)^j*(power h j).v ∧
    (power (neg h) j).d=(power h j).d := by
  rw [(powerRead (neg h) j).1,(powerRead (neg h) j).2,(powerRead h j).1,(powerRead h j).2]
  change (-h.v)^j=(-1:Int)^j*h.v^j ∧ h.d^j=h.d^j
  refine ⟨?_,rfl⟩
  induction j with
  | zero => rfl
  | succ j I => rw [Int.pow_succ,Int.pow_succ,Int.pow_succ,I,Int.mul_neg]; simp only [Int.neg_mul,Int.mul_neg,Int.mul_one,Int.mul_assoc]

#print axioms direct
#print axioms inverse
#print axioms powerRead
#print axioms reflectRead
end CoefficientPole.LaurentMagnitude0145
