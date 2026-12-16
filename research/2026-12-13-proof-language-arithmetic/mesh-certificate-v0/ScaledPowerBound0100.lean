import GeometricNames0100
set_option autoImplicit false
namespace CoefficientPole.ScaledPowerBound0100
open ModulusZone (Value)
open SquarefreeGuardTransfer (mag)
open RationalShiftFactor0000 (power)
open MovingWindow (atom)
local notation "M" => RealLinear.mul

theorem magMul (a b : Int) : mag (a*b)=mag a*mag b := by
  unfold mag; rw [Int.natAbs_mul]; exact Int.ofNat_mul _ _

/-- Fold the exponential growth factor into the displacement before
    applying the exact half-radius contraction. -/
theorem scaled (h r : Value) (C L : Int) (j : Nat) (C0 : 0≤C) (R0 : 0≤L)
    (H : 2*C*mag h.v≤h.d) (R : mag r.v≤(L*C^j)*r.d) :
    (2:Int)^j*mag (M (power h j) r).v≤L*(M (power h j) r).d := by
  let p := power h j
  have pos2 (n : Nat) : 0≤(2:Int)^n := by
    induction n with
    | zero => decide
    | succ j I => rw [Int.pow_succ]; exact Int.mul_nonneg I (by decide)
  have K := pos2 j
  have CL (x : Value) : mag (M (atom C) x).v=C*mag x.v := by
    change mag (C*x.v)=_
    rw [magMul,show mag C=C from Int.natAbs_of_nonneg C0]
  have U : 2*mag (M (atom C) h).v≤(M (atom C) h).d := by
    rw [CL,←Int.mul_assoc]
    simpa [RealLinear.mul,atom] using H
  have H1 (k : Nat) : (power (M (atom C) h) k).d=(power h k).d := by
    induction k with
    | zero => rfl
    | succ k I =>
      change (1*h.d)*(power (M (atom C) h) k).d=h.d*(power h k).d
      rw [Int.one_mul,I]
  have H2 (k : Nat) : mag (power (M (atom C) h) k).v=C^k*mag (power h k).v := by
    induction k with
    | zero => rfl
    | succ k I =>
      change mag ((M (atom C) h).v*(power (M (atom C) h) k).v)=
        C^(k+1)*mag (h.v*(power h k).v)
      rw [magMul,CL,I,Int.pow_succ,magMul]
      ac_rfl
  have X := GeometricNames0100.halfPower (M (atom C) h) U j
  rw [H1,H2] at X
  change (2:Int)^j*mag (p.v*r.v) ≤ L*(p.d*r.d)
  rw [magMul]
  calc
    _ = ((2:Int)^j*mag p.v)*mag r.v := by ac_rfl
    _ ≤ ((2:Int)^j*mag p.v)*((L*C^j)*r.d) := Int.mul_le_mul_of_nonneg_left R
      (Int.mul_nonneg K (Int.ofNat_zero_le _))
    _ = (L*r.d)*((2:Int)^j*(C^j*mag p.v)) := by ac_rfl
    _ ≤ (L*r.d)*p.d := Int.mul_le_mul_of_nonneg_left X (Int.mul_nonneg R0 (Int.le_of_lt r.pos))
    _ = _ := by ac_rfl

#print axioms scaled
end CoefficientPole.ScaledPowerBound0100
