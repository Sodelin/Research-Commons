import NamedLeadingBivariate0010
import RationalSymbolicFactor0010
import PoleNormalization0000
import CancelledHoleAudit2325
set_option autoImplicit false
namespace CoefficientPole.SymbolicResidual0015
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open MasonGuardPacket (inverseStock coefficients readPacket)
open SymbolicShift0000 (expand)
open RationalShiftFactor0000 (power)
open FiniteHornerModulus (eval)
open EndpointMotion (add)
open OrientedCut (neg)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open RationalProgram (inv)
open NamedLeadingBivariate0010 (suffix leading)
local notation "M" => RealLinear.mul

def disp (x y : Value) : Value := add y (neg x)

private theorem offset (r x : Value) : Same (add r (disp r x)) x := by
  simp only [disp,Same,add,AdjacentSplice.plus,OrientedCut.neg,Int.mul_add,Int.add_mul,
    Int.mul_neg,Int.neg_mul,Int.mul_assoc]
  have E : r.v*(x.d*(r.d*x.d))=x.d*(r.d*(r.v*x.d)) := by ac_rfl
  rw [E]
  rw [Int.add_comm (x.d*(r.d*(r.v*x.d))),Int.add_assoc,Int.add_left_neg,Int.add_zero]
  ac_rfl

private theorem assoc (a b c : Value) : Same (M a (M b c)) (M (M a b) c) := by
  simp [Same,RealLinear.mul,Int.mul_assoc]

private theorem mul_swap (a b c : Value) : Same (M a (M b c)) (M b (M a c)) := by
  simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem dist (a b c : Value) : Same (M a (add b c)) (add (M a b) (M a c)) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

private theorem addInter (a b c : Value) : Same (add (add a b) c) (add (add a c) b) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_comm,Int.mul_assoc,Int.mul_left_comm,Int.add_assoc,Int.add_comm,Int.add_left_comm]

private theorem split (cs : List Value) (h : Value) (k : Nat) :
    Same (eval h cs) (add (eval h (cs.take k)) (M (power h k) (eval h (cs.drop k)))) := by
  induction k generalizing cs with
  | zero => simp [eval,power,Same,RealLinear.mul,add,AdjacentSplice.plus,atom]
  | succ k ih =>
    cases cs with
    | nil => simp [eval,Same,RealLinear.mul,add,AdjacentSplice.plus,atom]
    | cons c cs =>
      change Same (add (M h (eval h cs)) c)
        (add (add (M h (eval h (cs.take k))) c)
          (M (M h (power h k)) (eval h (cs.drop k))))
      exact same_trans (carryAdd (prod rfl (ih cs)) rfl) (same_trans
        (carryAdd (same_trans (dist ..) (carryAdd rfl (assoc ..))) rfl) (addInter ..))

def residual (q : Row) (k : Nat) (x y : Value) : Value :=
  M (inverseStock q) (eval (disp x y) (((expand q.num).take k).map (E x)))

theorem decompose (q : Row) (k : Nat) (x y : Value) :
    Same (read q y) (add (residual q k x y) (M (power (disp x y) k) (suffix q k x y))) := by
  let h := disp x y
  let cs := (expand q.num).map (E x)
  let s := inverseStock q
  have A : Same (M s (eval h cs)) (read q y) :=
    same_trans (RationalSymbolicShift0005.packet q x h)
      (same_trans (HornerRecentering1130.eval_respects (offset x y) _) (readPacket q y))
  have B := same_trans (prod (x:=s) rfl (split cs h k))
    (same_trans (dist s _ _) (carryAdd rfl (mul_swap s (power h k) _)))
  have T : ∀ (f : List (List Int)) (i : Nat), ((f.map (E x)).take i) = (f.take i).map (E x) := by
    intro f i; induction i generalizing f with
    | zero => rfl
    | succ i ih => cases f with
      | nil => rfl
      | cons v vs => exact congrArg (List.cons (E x v)) (ih vs)
  have D : ∀ (f : List (List Int)) (i : Nat), ((f.map (E x)).drop i) = (f.drop i).map (E x) := by
    intro f i; induction i generalizing f with
    | zero => rfl
    | succ i ih => cases f with
      | nil => rfl
      | cons v vs => exact ih vs
  dsimp only [cs] at B
  rw [T,D] at B
  exact same_trans A.symm B

private theorem rearrange (a b c d e : Value) :
    Same (M (M a b) (M c (M d e))) (M (M a (M d (M c b))) e) := by
  simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem commute (a b : Value) : Same (M a b) (M b a) := by
  simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- Cross-multiplied additive correction for a genuinely nonzero raw
denominator and suffix. No assertion that the correction vanishes. -/
theorem crossCorrection (p q : Row) (k : Nat) (x y : Value)
    (D : (read q y).v≠0) (S : (suffix q k x y).v≠0) :
    let d := read q y
    let b := suffix q k x y
    let n := eval y (coefficients p)
    let w := power (disp x y) k
    let z := M w (M n (inv d))
    Same (add (M (M d b) z) (M n (residual q k x y))) (M (M d b) (NamedLeadingBivariate0010.leading p q k x y)) := by
  dsimp only
  let d := read q y
  let b := suffix q k x y
  let n := eval y (coefficients p)
  let w := power (disp x y) k
  let r := residual q k x y
  have A : Same (M (M d b) (M w (M n (inv d)))) (M n (M w b)) :=
     same_trans (rearrange d b w n (inv d))
       (CancelledHoleAudit2325.cancel_mul_inv d (M n (M w b)) D)
  have B : Same (M (M d b) (M n (inv b))) (M n d) := by
    have T : Same (M (M d b) (M n (inv b))) (M (M b (M n d)) (inv b)) := by
      simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    exact same_trans T (CancelledHoleAudit2325.cancel_mul_inv b (M n d) S)
  have C : Same (add (M w b) r) (add r (M w b)) := by
    simp [Same,add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.add_comm]
  exact same_trans (carryAdd A rfl)
    (same_trans (dist n _ _).symm (same_trans (prod rfl (same_trans C (decompose q k x y).symm)) B.symm))

#print axioms decompose
#print axioms crossCorrection
end CoefficientPole.SymbolicResidual0015
