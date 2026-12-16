import LaurentPrincipalSplit0115
import FiniteHornerDerivative
set_option autoImplicit false
namespace CoefficientPole.TaylorJetDerivative0150
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (derivative weighted scale)
open RationalJetPrefix0055 (jet offsetJet jetIndex)
open HigherQuotientRemainder0050 (coefficient step residual)
open LaurentPrincipalSplit0115 (appendOffset)
open RationalShiftFactor0000 (power)
open EndpointMotion (add)
local notation "M" => RealLinear.mul

def derivativeJet (B A : List Value) (m : Nat) : List Value :=
  (List.range m).map (fun i => scale (i+1) (coefficient B A (i+1)))

private theorem weightedIndex (X : List Value) (n i : Nat) :
    (weighted n X)[i]? = (X[i]?).map (scale (n+i)) := by
  induction i generalizing X n with
  | zero => cases X <;> rfl
  | succ i I =>
    cases X with
    | nil => rfl
    | cons c cs =>
      change (weighted (n+1) cs)[i]? = (cs[i]?).map (scale (n+(i+1)))
      rw [I,show n+1+i=n+(i+1) by omega]

private theorem offsetLength (B A : List Value) (m j : Nat) :
    (offsetJet B m A j).length=m := by
  induction m generalizing A j with
  | zero => rfl
  | succ m I => simp only [offsetJet,List.length_cons,I]

private theorem weightedLength (X : List Value) (m : Nat) : (weighted m X).length=X.length := by
  induction X generalizing m with
  | nil => rfl
  | cons c cs I => simp only [weighted,List.length_cons,I]

theorem coefficientwise (B A : List Value) (m : Nat) :
    derivative (jet B A (m+1)) = derivativeJet B A m := by
  apply List.ext_getElem?
  intro i
  let T := offsetJet B m (step B A) 1
  have D : (weighted 1 T).length=m :=
    (weightedLength T 1).trans (offsetLength _ _ _ _)
  change (weighted 1 T)[i]? = (derivativeJet B A m)[i]?
  unfold derivativeJet
  by_cases I : i<m
  · have J := jetIndex B A (m+1) (i+1) (Nat.succ_lt_succ I)
    change T[i]? = some (coefficient B A (i+1)) at J
    rw [weightedIndex,J,List.getElem?_map,List.getElem?_range I]
    rw [Nat.add_comm 1 i]
    rfl
  · rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_of_eq D) (Nat.le_of_not_lt I))]
    symm
    apply List.getElem?_eq_none
    rw [List.length_map,List.length_range]
    exact Nat.le_of_not_lt I

private theorem weightedAppend (X Y : List Value) (n : Nat) :
    weighted n (X++Y) = weighted n X ++ weighted (n+X.length) Y := by
  induction X generalizing n with
  | nil => rfl
  | cons c cs I =>
    simp only [List.cons_append,weighted,List.length_cons,I]
    rw [show n+1+cs.length=n+(cs.length+1) by omega]

private theorem evalAppend (h : Value) (A B : List Value) :
    Same (eval h (A++B)) (add (eval h A) (M (power h A.length) (eval h B))) := by
  induction A with
  | nil => simp [eval,power,Same,add,AdjacentSplice.plus,RealLinear.mul,atom]
  | cons c cs ih =>
    refine same_trans (carryAdd (prod rfl ih) rfl) ?_
    simp [eval,power,Same,add,AdjacentSplice.plus,RealLinear.mul,
      Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

def derivativeTail (B A : List Value) (m j : Nat) : List Value :=
  weighted (m+1) (offsetJet B j (residual B (m+1) A) (m+1))

theorem tailFactor (B A : List Value) (h : Value) (m j : Nat) :
    Same (eval h (derivative (jet B A (m+1+j))))
      (add (eval h (derivativeJet B A m)) (M (power h m) (eval h (derivativeTail B A m j)))) := by
  unfold derivativeTail jet
  rw [appendOffset,Nat.zero_add]
  rw [←coefficientwise B A m]
  let T := offsetJet B m (step B A) 1
  let U := offsetJet B j (residual B (m+1) A) (m+1)
  change Same (eval h (weighted 1 (T++U)))
    (add (eval h (weighted 1 T)) (M (power h m) (eval h (weighted (m+1) U))))
  have Z : T.length=m := offsetLength .. 
  rw [weightedAppend,Z,Nat.add_comm 1 m]
  have E := evalAppend h (weighted 1 T) (weighted (m+1) U)
  rwa [weightedLength,Z] at E

#print axioms coefficientwise
#print axioms tailFactor
end CoefficientPole.TaylorJetDerivative0150
