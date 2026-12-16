import RationalJetPrefix0055
import CancelledHoleAudit2325
set_option autoImplicit false
namespace CoefficientPole.LaurentPrincipalSplit0115
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteHornerModulus (eval)
open HigherQuotientRemainder0050 (step residual)
open RationalJetPrefix0055 (jet offsetJet)
open RationalShiftFactor0000 (power)
open EndpointMotion (add)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

theorem appendOffset (B A : List Value) (k j s : Nat) :
    offsetJet B (k+j) A s =
      offsetJet B k A s ++ offsetJet B j (residual B k A) (s+k) := by
  induction k generalizing A s with
  | zero => simp [offsetJet,residual]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [offsetJet,residual,List.cons_append]
    rw [ih (step B A) (s+1), show s+1+k=s+(k+1) by omega]

private theorem evalAppend (h : Value) (A B : List Value) :
    Same (eval h (A++B)) (add (eval h A) (M (power h A.length) (eval h B))) := by
  induction A with
  | nil => simp [eval,power,Same,add,AdjacentSplice.plus,RealLinear.mul,atom]
  | cons c cs ih =>
    refine same_trans (carryAdd (prod rfl ih) rfl) ?_
    simp [eval,power,Same,add,AdjacentSplice.plus,RealLinear.mul,
      Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

    omega
private theorem len (B A : List Value) (k s : Nat) : (offsetJet B k A s).length=k := by
  induction k generalizing A s with
  | zero => rfl
  | succ k ih => simp only [offsetJet,List.length_cons,ih]

def principal (B A : List Value) (h : Value) (k : Nat) : Value :=
  M (eval h (jet B A k)) (inv (power h k))

def regular (B A : List Value) (h : Value) (k j : Nat) : Value :=
  eval h (offsetJet B j (residual B k A) k)

theorem residualAppend (B A : List Value) (k i : Nat) :
    residual B i (residual B k A) = residual B (k+i) A := by
  induction k generalizing A with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (step B A)

/-- The regular readout has the original coefficient k+i at exponent i. -/
theorem regularIndex (B A : List Value) (k j i : Nat) (I : i<j) :
    (offsetJet B j (residual B k A) k)[i]? =
      some (HigherQuotientRemainder0050.coefficient B A (k+i)) := by
  rw [RationalJetPrefix0055.indexOffset _ _ _ _ _ I, residualAppend]
  rfl

theorem split (B A : List Value) (h : Value) (k j : Nat) (H : h.v≠0) :
    Same (M (eval h (jet B A (k+j))) (inv (power h k)))
      (add (principal B A h k) (regular B A h k j)) := by
  unfold principal regular jet
  rw [appendOffset, Nat.zero_add]
  have T := evalAppend h (offsetJet B k A 0) (offsetJet B j (residual B k A) k)
  rw [len] at T
  refine same_trans (prod T rfl) (same_trans ?_
    (carryAdd rfl (CancelledHoleAudit2325.cancel_mul_inv _ _
      (RationalJetRemainder0055.powerNonzero h H k))))
  simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms appendOffset
#print axioms regularIndex
#print axioms split
end CoefficientPole.LaurentPrincipalSplit0115
