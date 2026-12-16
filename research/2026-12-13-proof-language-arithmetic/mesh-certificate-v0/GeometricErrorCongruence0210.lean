import RationalGeometricError0110
set_option autoImplicit false
namespace CoefficientPole.GeometricErrorCongruence0210
open ModulusZone (Value)
open AdjacentSplice (Same)
open SquarefreeGuardTransfer (mag same_mag)
open EndpointMotion (add)
open OrientedCut (neg)
theorem replaceTarget {u v w : Value} {j : Nat} {L U : Int} (E : GeometricNames0100.Error j L u v)
    (A : Same v w) (W : L≤U) : GeometricNames0100.Error j U u w := by
  have S := same_mag (GaugeReplay.carryAdd A (show Same (neg u) (neg u) from rfl))
  change mag (v.v*u.d + -u.v*v.d)*(w.d*u.d) =
    mag (w.v*u.d + -u.v*w.d)*(v.d*u.d) at S
  rw [Int.neg_mul,Int.neg_mul,←Int.sub_eq_add_neg,←Int.sub_eq_add_neg] at S
  unfold GeometricNames0100.Error at *
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos v.pos u.pos)
  rw [Int.mul_assoc,←S]
  calc
    _ = ((2:Int)^j*mag (v.v*u.d-u.v*v.d))*(w.d*u.d) := by ac_rfl
    _ ≤ (L*(u.d*v.d))*(w.d*u.d) := Int.mul_le_mul_of_nonneg_right E (Int.le_of_lt (Int.mul_pos w.pos u.pos))
    _ ≤ (U*(u.d*v.d))*(w.d*u.d) := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_right W (Int.le_of_lt (Int.mul_pos u.pos v.pos)))
      (Int.le_of_lt (Int.mul_pos w.pos u.pos))
    _ = _ := by ac_rfl

theorem symmetric {u v : Value} {j : Nat} {L : Int} (H : GeometricNames0100.Error j L u v) :
    GeometricNames0100.Error j L v u := by
  unfold GeometricNames0100.Error at *
  rw [show u.v*v.d-v.v*u.d = -(v.v*u.d-u.v*v.d) by omega]
  simp only [SquarefreeGuardTransfer.mag, Int.natAbs_neg]
  rwa [Int.mul_comm v.d u.d]

/-- Cross-fraction equality transports the exact same bound at either endpoint.
    No choice of canonical representative is needed. -/
theorem congr {u v x y : Value} {j : Nat} {L U : Int} (E : GeometricNames0100.Error j L u v)
    (A : Same u x) (B : Same v y) (W : L≤U) : GeometricNames0100.Error j U x y :=
  symmetric (replaceTarget (symmetric (replaceTarget E B W)) A (Int.le_refl _))

#print axioms congr
end CoefficientPole.GeometricErrorCongruence0210
