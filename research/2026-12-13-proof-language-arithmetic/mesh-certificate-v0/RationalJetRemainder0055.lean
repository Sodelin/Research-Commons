import HigherQuotientRemainder0050
set_option autoImplicit false
namespace CoefficientPole.RationalJetRemainder0055
open ModulusZone (Value)
open MovingWindow (atom)
open EndpointMotion (add)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteHornerModulus (eval)
open RationalShiftFactor0000 (power)
open HigherQuotientRemainder0050 (head step residual jetPrefix coefficient cleared)
open RationalProgram (inv)
local notation "M" => RealLinear.mul
local notation "Q" => RationalCancellationRead2330.quotientSame

theorem powerNonzero (x : Value) (Z : x.v≠0) (j : Nat) : (power x j).v≠0 := by
  induction j with
  | zero => exact (by decide : (1 : Int) ≠ 0)
  | succ j ih => exact Int.mul_ne_zero Z ih

private theorem rightDistribute (a b c : Value) :
    Same (M (add a b) c) (add (M a c) (M b c)) := by
  simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.add_mul,Int.mul_add,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem assoc (a b c : Value) : Same (M (M a b) c) (M a (M b c)) := by
  simp [Same,RealLinear.mul,Int.mul_assoc]

private theorem cancelRightFactor (c a b : Value) (C : c.v≠0) (B : b.v≠0) :
    Same (M (M a b) (inv (M c b))) (M a (inv c)) :=
  Q (M a b) (M c b) a c (Int.mul_ne_zero C B) C
    (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])

/-- Exact Taylor remainder at any finite order and rational input.
    This needs only the constant-stock and evaluated-stock guards.
    There is no division by the displacement itself. -/
theorem uncleared (B A : List Value) (h : Value) (j : Nat)
    (Z : (head B).v≠0) (D : (eval h B).v≠0) :
    let b := eval h B
    let c := power (head B) j
    Same (M (eval h A) (inv b))
      (add (M (eval h (jetPrefix B j A)) (inv c))
        (M (power h j) (M (eval h (residual B j A)) (inv (M c b))))) := by
  dsimp only
  let b := eval h B
  let c := power (head B) j
  let p := eval h (jetPrefix B j A)
  let r := eval h (residual B j A)
  let t := power h j
  have C : c.v≠0 := powerNonzero (head B) Z j
  have S : Same (M (eval h A) (inv b)) (M (M c (eval h A)) (inv (M c b))) :=
    Q _ b _ _ D (Int.mul_ne_zero C D)
      (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  have P : Same (M (M b p) (inv (M c b))) (M p (inv c)) :=
    same_trans (prod (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]) rfl)
      (cancelRightFactor c p b C D)
  exact same_trans S (same_trans (prod (cleared B A h j) rfl)
    (same_trans (rightDistribute ..) (carryAdd P (assoc t r (inv (M c b))))))

#print axioms uncleared
end CoefficientPole.RationalJetRemainder0055
