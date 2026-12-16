import LaurentPrincipalSplit0115
import LaurentCompleted0115
import HigherStockGuard0050
set_option autoImplicit false
namespace CoefficientPole.LaurentRegularIdentity0120
open ModulusZone (Value)
open MovingWindow (atom)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open FiniteHornerModulus (eval)
open HigherQuotientRemainder0050 (head residual coefficient)
open RationalJetPrefix0055 (jet exactJet)
open RationalShiftFactor0000 (power)
open LaurentPrincipalSplit0115 (principal)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

def raw (B A : List Value) (h : Value) (k : Nat) : Value :=
  M (M (eval h A) (inv (eval h B))) (inv (power h k))

private theorem distrib (u v w : Value) : Same (M (add u v) w) (add (M u w) (M v w)) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

def tail (B A : List Value) (h : Value) (k : Nat) : Value :=
  M (eval h (residual B k A)) (inv (M (power (head B) k) (eval h B)))

theorem sumExact (B A : List Value) (h : Value) (k : Nat) (H : h.v≠0)
    (C : (head B).v≠0) (D : (eval h B).v≠0) :
    Same (raw B A h k) (add (principal B A h k) (tail B A h k)) := by
  unfold raw principal
  refine same_trans (prod (exactJet B A h k C D) rfl) (same_trans ?_
    (carryAdd rfl (CancelledHoleAudit2325.cancel_mul_inv _ _
      (RationalJetRemainder0055.powerNonzero h H k))))
  exact distrib _ _ _

theorem subtractExact (B A : List Value) (h : Value) (k : Nat) (H : h.v≠0)
    (C : (head B).v≠0) (D : (eval h B).v≠0) :
    Same (add (raw B A h k) (neg (principal B A h k))) (tail B A h k) := by
  refine same_trans (carryAdd (sumExact B A h k H C D) rfl) ?_
  simp only [Same,add,neg,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

#print axioms sumExact
#print axioms subtractExact
open MasonGeneralRationalABC (Row)
open HigherQuotientRemainder0050 (slots evalSlots)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open SymbolicResidual0015 (disp)
open LaurentCompleted0115 (reciprocal)
open ControlledQuotientJets0050 (denominatorHead)
open HigherStockGuard0050 (denominator)
open CompletedTaylorCleared0055 (rem)

private theorem nz {x y : Value} (S : Same x y) (H : y.v≠0) : x.v≠0 := by
  intro Z
  change x.v*y.d = y.v*x.d at S
  rw [Z,Int.zero_mul] at S
  exact Int.mul_ne_zero H (Int.ne_of_gt x.pos) S.symm

private theorem pow {x y : Value} (S : Same x y) (k : Nat) :
    Same (power x k) (SquarefreeGuardTransfer.power y k) := by
  induction k with
  | zero => rfl
  | succ _ I => exact prod S I

private theorem negSame {x y : Value} (S : Same x y) : Same (neg x) (neg y) := by
  change -x.v*y.d = -y.v*x.d
  rw [Int.neg_mul, Int.neg_mul, S]

private theorem comm (x y : Value) : Same (M x y) (M y x) := by
  simp only [Same,RealLinear.mul,Int.mul_comm]

private theorem unit (x : Value) : Same (M (atom 1) x) x := by
  simp only [Same,RealLinear.mul,atom,Int.one_mul,Int.mul_one,Int.mul_comm]

theorem canonical (p q : Row) (l k : Nat) (x y : Value)
    (H : (disp x y).v≠0) (C : (suffix q k x x).v≠0) (D : (suffix q k x y).v≠0) :
    Same (add (M (quotient (suffix p l) (suffix q k) x y) (reciprocal k x y))
      (neg (M (eval (disp x y) (jet (slots q k x) (slots p l x) k)) (reciprocal k x y))))
      (quotient (rem p q l k k) (denominator q k 1 k) x y) := by
  let h := disp x y
  let B := slots q k x
  let A := slots p l x
  let s := suffix q k x y
  let t := suffix q k x x
  have ES : Same (eval h B) s := evalSlots q k x y
  have E0 : Same (head B) t := denominatorHead q k x
  have J : Same (M (eval h A) (inv (eval h B))) (quotient (suffix p l) (suffix q k) x y) :=
    RationalCancellationRead2330.quotientSame _ _ _ _ (nz ES D) D
      (same_trans (prod (evalSlots p l x y) ES.symm) (comm _ _))
  have R : Same (reciprocal k x y) (inv (power h k)) := unit _
  have SD : Same (M (power (head B) k) (eval h B)) (denominator q k 1 k x y) := by
    change Same (M (power (head B) k) (eval h B))
      (M (M s (atom 1)) (SquarefreeGuardTransfer.power t k))
    exact same_trans (prod (pow E0 k) (same_trans ES (same_trans (unit _).symm (comm _ _)))) (comm _ _)
  have DZ : (denominator q k 1 k x y).v≠0 := by
    change (s.v*1)*(SquarefreeGuardTransfer.power t k).v≠0
    rw [Int.mul_one]
    exact Int.mul_ne_zero D (nz (pow (show Same t t from rfl) k).symm (RationalJetRemainder0055.powerNonzero t C k))
  refine same_trans (carryAdd (prod J.symm R) (negSame (prod rfl R))) ?_
  refine same_trans (subtractExact B A h k H (nz E0 C) (nz ES D)) ?_
  exact RationalCancellationRead2330.quotientSame _ _ _ _ (nz SD DZ) DZ
    (same_trans (prod rfl SD.symm) (comm _ _))

#print axioms canonical
private theorem atZero (h : Value) (Z : h.v=0) (cs : List Value) :
    Same (eval h cs) (head cs) := by
  cases cs with
  | nil => rfl
  | cons c ws =>
    simp [head,eval,Same,add,AdjacentSplice.plus,RealLinear.mul,Z,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

/-- The extension's center value is Taylor coefficient k, not a pole sample. -/
theorem centerValue (B A : List Value) (h : Value) (k : Nat) (Z : h.v=0) :
    Same (tail B A h k) (coefficient B A k) := by
  unfold tail coefficient
  refine prod (atZero h Z _) (WindowPacket.inv_same ?_)
  exact same_trans (prod rfl (atZero h Z B)) (comm _ _)

#print axioms centerValue
end CoefficientPole.LaurentRegularIdentity0120
