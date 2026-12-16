import RationalJetRemainder0055
import BoundedPoleError0000
set_option autoImplicit false
namespace CoefficientPole.RationalJetResidual0055
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open RationalShiftFactor0000 (power)
open HigherQuotientRemainder0050 (head jetPrefix residual coefficient)
open RationalProgram (inv Away)
open WindowOscillation (InWindow)
open SquarefreeGuardTransfer (mag)
open OrientedCut (neg)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
local notation:70 a " ⊗ " b => RealLinear.mul a b

def remainder (B A : List Value) (j : Nat) (h : Value) : Value :=
  eval h (residual B j A) ⊗ inv (power (head B) j ⊗ eval h B)

private theorem comm (u v : Value) : Same (u ⊗ v) (v ⊗ u) := by
  simp [Same,RealLinear.mul,Int.mul_comm]

private theorem evalAtZero (B : List Value) : Same (eval (atom 0) B) (head B) := by
  cases B with
  | nil => rfl
  | cons b bs =>
    simp [eval,head,Same,add,AdjacentSplice.plus,RealLinear.mul,atom,Int.mul_assoc]

/-- What remains after dividing the exact post-jet error by its known
    displacement power has the next coefficient at the center. -/
theorem atZero (B A : List Value) (j : Nat) :
    Same (remainder B A j (atom 0)) (coefficient B A j) := by
  have X : Same (power (head B) j ⊗ eval (atom 0) B) (power (head B) (j+1)) :=
    same_trans (prod rfl (evalAtZero B)) (comm _ _)
  exact prod (evalAtZero _) (WindowPacket.inv_same X)

/-- Linear error of the last normalized remainder, at every finite order.
    The residual approaches the actual jth coefficient rather than just
    some supplied completion of the residual. -/
theorem linear (B A : List Value) (j : Nat) {a b : Value}
    (Z : InWindow (atom 0) a b) (C : (head B).v≠0) {k : Int} (K : 0<k)
    (G : ∀ h, InWindow h a b → Away k (eval h B)) :
    ∃ L : Int, 0<L ∧ ∀ h, InWindow h a b →
      let D := add (remainder B A j h) (neg (coefficient B A j))
      mag D.v*h.d≤L*mag h.v*D.d := by
  let v := power (head B) j
  let A' := residual B j A
  let B' := PolynomialIntegralScalar.coefficients v B
  have V := RationalJetRemainder0055.powerNonzero (head B) C j
  have aV : Away v.d v := by
    have M : 1≤mag v.v := Int.ofNat_le.mpr (Int.natAbs_pos.mpr V)
    apply (SquarefreeGuardTransfer.away_mag v.pos).mpr
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left M (Int.le_of_lt v.pos)
  have J : 0<v.d*k := Int.mul_pos v.pos K
  have recode (h : Value) : Same (v ⊗ eval h B) (eval h B') :=
    same_trans (comm _ _) (PolynomialIntegralScalar.eval_scale ..).symm
  have guard (h : Value) (W : InWindow h a b) : Away (v.d*k) (eval h B') :=
    SquarefreeGuardTransfer.same_away J (recode h)
      (SquarefreeGuardTransfer.away_product v.pos K aV (G h W))
  have q (h : Value) : Same (remainder B A j h) (QuotientPacket.val A' B' h) :=
    prod rfl (WindowPacket.inv_same (recode h))
  obtain ⟨L,P,F⟩ := BoundedPoleError0000.quotientSecantBound A' B' J guard
  refine ⟨L,P,fun h W => ?_⟩
  have sameneg {u v : Value} (H : Same u v) : Same (neg u) (neg v) := by
    unfold Same neg
    rw [Int.neg_mul,Int.neg_mul,H]
  have E := carryAdd (q h) (sameneg (same_trans (atZero B A j).symm (q (atom 0))))
  exact BoundedPoleError0000.scaledBound
    (same_trans E (PoleNormalization0000.increment A' B' h J (guard _ Z) (guard _ W)))
    (F _ _ Z W)

#print axioms linear
#print axioms atZero
end CoefficientPole.RationalJetResidual0055
