import MasonSupportZero1925
set_option autoImplicit false
namespace CoefficientPole.MasonRootFiber
open ModulusZone (Value)
open AdjacentSplice (Same)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open MasonSquarefreeSupport (support)
open MasonRawMultiplicityBasis (Basis)
open MasonSupportZero (zeroRecode exactZero)

theorem readInput (p : Row) {x y : Value} (H : Same x y) : Same (read p x) (read p y) :=
  CubicTiltFTC.prod rfl (HornerPacket.eval_same (p.num.map MovingWindow.atom) H)

theorem sameFiber {p : Row} (B C : Basis p.num) {x y : Value} (H : Same x y) :
    (read (support B) x).v=0 ↔ (read (support C) y).v=0 :=
  (exactZero B x).trans ((zeroRecode (readInput p H)).trans (exactZero C y).symm)

theorem squareReadNonnegative {q s : Value} (H : Same q (RealLinear.mul s s)) :
    0 ≤ q.v := by
  change q.v*(s.d*s.d) = (s.v*s.v)*q.d at H
  have P : 0 ≤ (s.v*s.v)*q.d := by
    apply Int.mul_nonneg _ (Int.le_of_lt q.pos)
    rcases Int.lt_trichotomy s.v 0 with h | h | h
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
    · simp [h]
    · exact Int.le_of_lt (Int.mul_pos h h)
  have R : 0*(s.d*s.d) ≤ q.v*(s.d*s.d) := by rwa [Int.zero_mul,H]
  exact Int.le_of_mul_le_mul_right R (Int.mul_pos s.pos s.pos)

#print axioms readInput
#print axioms sameFiber
#print axioms squareReadNonnegative
end CoefficientPole.MasonRootFiber
