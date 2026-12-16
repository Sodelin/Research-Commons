import RationalJetRemainder0055
set_option autoImplicit false
namespace CoefficientPole.RationalJetPrefix0055
open ModulusZone (Value)
open MovingWindow (atom)
open EndpointMotion (add)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteHornerModulus (eval)
open RationalShiftFactor0000 (power)
open HigherQuotientRemainder0050 (head step residual jetPrefix coefficient)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

def offsetJet (B : List Value) : Nat → List Value → Nat → List Value
  | 0,_,_ => []
  | j+1,A,s =>
      M (head A) (inv (power (head B) (s+1))) :: offsetJet B j (step B A) (s+1)

def jet (B A : List Value) (j : Nat) : List Value := offsetJet B j A 0

private theorem powerAppend (x : Value) (m n : Nat) :
    Same (M (power x m) (power x n)) (power x (m+n)) := by
  induction m with
  | zero => simp [power,Same,RealLinear.mul,atom]
  | succ m ih =>
    rw [Nat.succ_add]
    exact same_trans (show Same (M (M x (power x m)) (power x n))
      (M x (M (power x m) (power x n))) by simp [Same,RealLinear.mul,Int.mul_assoc]) (prod rfl ih)

private theorem firstSlot (b a : Value) (j n : Nat) (Z : b.v≠0) :
    Same (M (M (power b j) a) (inv (power b (j+n))))
      (M a (inv (power b n))) := by
  apply RationalCancellationRead2330.quotientSame
  · exact RationalJetRemainder0055.powerNonzero b Z _
  · exact RationalJetRemainder0055.powerNonzero b Z _
  exact same_trans (show Same (M (M (power b j) a) (power b n))
    (M (M (power b j) (power b n)) a) by
    simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc])
    (prod (powerAppend b j n) rfl)

private theorem scaledHorner (h p c z : Value) :
    Same (M (add (M h p) c) z) (add (M h (M p z)) (M c z)) := by
  simp [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.add_mul,Int.mul_add,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem offsetSound (B A : List Value) (h : Value) (j s : Nat) (Z : (head B).v≠0) :
    Same (M (eval h (jetPrefix B j A)) (inv (power (head B) (j+s))))
      (eval h (offsetJet B j A s)) := by
  induction j generalizing A s with
  | zero => simp [jetPrefix,offsetJet,eval,Same,RealLinear.mul,atom]
  | succ j ih =>
    have S : j+1+s=j+(s+1) := by omega
    change Same (M (add (M h (eval h (jetPrefix B j (step B A)))) (M (power (head B) j) (head A)))
      (inv (power (head B) (j+1+s))))
      (add (M h (eval h (offsetJet B j (step B A) (s+1)))) (M (head A) (inv (power (head B) (s+1)))))
    rw [S]
    exact same_trans (scaledHorner ..) (carryAdd (prod rfl (ih (step B A) (s+1))) (firstSlot _ _ _ _ Z))

theorem indexOffset (B A : List Value) (j s i : Nat) (H : i<j) :
    (offsetJet B j A s)[i]? =
      some (M (head (residual B i A)) (inv (power (head B) (s+i+1)))) := by
  induction i generalizing A j s with
  | zero =>
    cases j with
    | zero => exact (Nat.not_lt_zero _ H).elim
    | succ j => rfl
  | succ i ih =>
    cases j with
    | zero => exact (Nat.not_lt_zero _ H).elim
    | succ j =>
      have S : s+1+i+1=s+(i+1)+1 := by omega
      change (offsetJet B j (step B A) (s+1))[i]? =
        some (M (head (residual B i (step B A))) (inv (power (head B) (s+(i+1)+1))))
      rw [←S]
      exact ih (step B A) j (s+1) (Nat.lt_of_succ_lt_succ H)

theorem jetIndex (B A : List Value) (j i : Nat) (H : i<j) :
    (jet B A j)[i]? = some (coefficient B A i) := by
  simpa only [jet,coefficient,Nat.zero_add] using indexOffset B A j 0 i H

theorem exactJet (B A : List Value) (h : Value) (j : Nat)
    (Z : (head B).v≠0) (D : (eval h B).v≠0) :
    Same (M (eval h A) (inv (eval h B)))
      (add (eval h (jet B A j))
        (M (power h j) (M (eval h (residual B j A))
          (inv (M (power (head B) j) (eval h B)))))) := by
  have T := offsetSound B A h j 0 Z
  rw [Nat.add_zero] at T
  exact same_trans (RationalJetRemainder0055.uncleared B A h j Z D) (carryAdd T rfl)

#print axioms jetIndex
#print axioms exactJet
end CoefficientPole.RationalJetPrefix0055
