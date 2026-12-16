import RationalCancellationRead2330
import QuotientPacket
set_option autoImplicit false
namespace CoefficientPole.PoleNormalization0000
open ModulusZone (Value)
open RationalProgram (Away inv)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteHornerModulus (eval)

local notation:70 x " ⊗ " y => RealLinear.mul x y

/-- Exact normalization of the quotient when a denominator evaluation
    comes with a multiplicative factorization. Nonzero inputs are
    required only on the actual fraction domain. -/
theorem normalize {w n d b : Value} (H : Same d (w ⊗ b)) (D : d.v≠0) :
    Same (w ⊗ (n ⊗ inv d)) (n ⊗ inv b) := by
  have B : b.v≠0 := by
    intro E
    exact D ((MasonSupportZero.zeroRecode H).mpr (show w.v*b.v=0 by rw [E,Int.mul_zero]))
  have S : Same ((w ⊗ n) ⊗ b) (d ⊗ n) := by
    have T : Same ((w ⊗ n) ⊗ b) ((w ⊗ b) ⊗ n) := by
      unfold Same RealLinear.mul
      dsimp only
      ac_rfl
    exact same_trans T (CubicTiltFTC.prod H.symm rfl)
  have A : Same (w ⊗ (n ⊗ inv d)) ((w ⊗ n) ⊗ inv d) := by
    unfold Same RealLinear.mul
    dsimp only
    ac_rfl
  exact same_trans A (RationalCancellationRead2330.quotientSame _ _ _ _ D B S)

/-- The normalized quotient minus its constant reading is exactly the
    displacement times a finite divided quotient (not a series). -/
theorem increment (cs bs : List Value) (h : Value) {k : Int}
    (K : 0<k) (A : Away k (eval (atom 0) bs)) (B : Away k (eval h bs)) :
    Same (add (QuotientPacket.val cs bs h) (neg (QuotientPacket.val cs bs (atom 0))))
      (h ⊗ QuotientPacket.divided cs bs (atom 0) h) := by
  have T := QuotientPacket.change cs bs K A B
  have E : Same (WindowSlope.area (atom 0) h (QuotientPacket.divided cs bs (atom 0) h))
      (h ⊗ QuotientPacket.divided cs bs (atom 0) h) := by
    unfold Same WindowSlope.area AdjacentSplice.delta RealLinear.mul atom
    dsimp only
    simp only [Int.mul_one,Int.zero_mul,Int.sub_zero]
  exact same_trans T.symm E

theorem normalizedIncrement (cs bs : List Value) (h w n d : Value) {k : Int}
    (N : Same n (eval h cs)) (H : Same d (w ⊗ eval h bs)) (D : d.v≠0)
    (K : 0<k) (A : Away k (eval (atom 0) bs)) (B : Away k (eval h bs)) :
    Same (add (w ⊗ (n ⊗ inv d)) (neg (QuotientPacket.val cs bs (atom 0))))
      (h ⊗ QuotientPacket.divided cs bs (atom 0) h) :=
  same_trans (GaugeReplay.carryAdd (same_trans (normalize H D) (CubicTiltFTC.prod N rfl)) rfl)
    (increment cs bs h K A B)

#print axioms normalize
#print axioms normalizedIncrement
end CoefficientPole.PoleNormalization0000
