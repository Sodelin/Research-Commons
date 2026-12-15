import MasonGuardBezout1920
import FiniteHornerDerivative
set_option autoImplicit false
namespace CoefficientPole.MasonSupportDiagonal
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read E)
open MasonSquarefreeSupport (support)
open MasonGuardBezout (derivative)
open MasonRawMultiplicityBasis (Basis)
open ListDegree (scaleRows diffList)

private theorem weighted (x : Value) (p : List Int) (n : Nat) :
    Same (FiniteHornerModulus.eval x (FiniteHornerDerivative.weighted n (p.map atom)))
      (E x (scaleRows n p)) := by
  induction p generalizing n with
  | nil => rfl
  | cons c cs ih =>
    exact GaugeReplay.carryAdd (CubicTiltFTC.prod rfl (ih (n+1))) (by
      change Same (FiniteHornerDerivative.scale n (atom c)) (atom (Int.ofNat n*c))
      simp [Same,FiniteHornerDerivative.scale,RealLinear.mul,atom,Int.mul_comm])

theorem diagonalRaw (x : Value) (p : List Int) :
    Same (FiniteHornerSecant.secant x x (p.map atom)) (E x (diffList p)) := by
  refine same_trans (FiniteHornerDerivative.diagonal x (p.map atom)) ?_
  cases p with
  | nil => rfl
  | cons c cs => exact weighted x cs 1

theorem diagonal {p : Row} (B : Basis p.num) (x : Value) :
    Same (FiniteHornerSecant.secant x x ((support B).num.map atom)) (read (derivative B) x) := by
  refine same_trans (diagonalRaw x (support B).num) ?_
  simp [Same,MasonGuardRational.read,MasonGuardBezout.derivative,MasonGuardBezout.intRow,RealLinear.mul]

theorem slopeWindow {p : Row} (B : Basis p.num) (a b : Value) :
    ∃ M L : Int, 0<M ∧ 0<L ∧ ∀ x, WindowOscillation.InWindow x a b →
      (2*M)*SquarefreeGuardTransfer.mag (read (support B) x).v ≤ (read (support B) x).d →
      RationalProgram.Away (2*L) (FiniteHornerSecant.secant x x ((support B).num.map atom)) := by
  obtain ⟨M,L,MP,LP,H⟩ := MasonGuardBezout.slopeWindow B a b
  exact ⟨M,L,MP,LP,fun x X S=>SquarefreeGuardTransfer.same_away
    (Int.mul_pos (by decide) LP) (diagonal B x).symm (H x X S)⟩

#print axioms diagonal
#print axioms slopeWindow
end CoefficientPole.MasonSupportDiagonal
