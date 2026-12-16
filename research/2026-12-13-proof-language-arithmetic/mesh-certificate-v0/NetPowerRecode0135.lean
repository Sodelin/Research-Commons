import CompletedJointCorrection0135
set_option autoImplicit false
namespace CoefficientPole.NetPowerRecode0135
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open AdjacentSplice (Same same_trans)
open RationalProgram (inv)
open MasonGuardRational (read)
open MovingWindow (atom)
local notation "M" => RealLinear.mul

private theorem addPower (h : Value) (a b : Nat) :
    Same (power h (a+b)) (M (power h a) (power h b)) := by
  induction b with
  | zero => simp [power,Same,RealLinear.mul,atom]
  | succ b ih =>
    exact same_trans (CubicTiltFTC.prod rfl ih) (by
      change Same (M h (M (power h a) (power h b))) (M (power h a) (M h (power h b)))
      simp [Same,RealLinear.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm])

private theorem invMul (u v : Value) (U : u.v≠0) (V : v.v≠0) :
    Same (inv (M u v)) (M (inv u) (inv v)) := by
  have C : Same (M (M u v) (M (inv u) (inv v))) (atom 1) := by
    have E : Same (M (M u v) (M (inv u) (inv v))) (M (M (M v u) (inv u)) (inv v)) := by
      simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    have F : Same (M (M v u) (inv u)) v :=
      same_trans (CubicTiltFTC.prod (by simp [Same,RealLinear.mul,Int.mul_comm] : Same (M v u) (M u v)) rfl)
        (CancelledHoleAudit2325.cancel_mul_inv u v U)
    have G : Same (M v (inv v)) (atom 1) :=
      same_trans (by simp [Same,RealLinear.mul,atom] : Same (M v (inv v)) (M (M v (atom 1)) (inv v)))
        (CancelledHoleAudit2325.cancel_mul_inv v (atom 1) V)
    exact same_trans E (same_trans (CubicTiltFTC.prod F rfl) G)
  have T := RationalCancellationRead2330.quotientSame (atom 1) (M u v) (M (inv u) (inv v)) (atom 1)
    (Int.mul_ne_zero U V) (by decide) (same_trans (by simp [Same,RealLinear.mul,atom]) C.symm)
  exact same_trans (by simp [Same,RealLinear.mul,atom]) (same_trans T (by simp [Same,RealLinear.mul,atom,inv]))

theorem net (p q : Row) (l k : Nat) (x y : Value)
    (H : (disp x y).v≠0) (Q : (read q y).v≠0) :
    Same (CompletedJointCorrection0135.netNormalized p q l k x y)
      (if l≤k then NamedSynchronized0020.normalized p q (k-l) x y
        else M (inv (power (disp x y) (l-k)))
          (M (FiniteHornerModulus.eval y (MasonGuardPacket.coefficients p)) (inv (read q y)))) := by
  let h := disp x y
  let a := read p y
  let b := read q y
  have powerNZ (j : Nat) := RationalJetRemainder0055.powerNonzero h H j
  have S : Same a (FiniteHornerModulus.eval y (MasonGuardPacket.coefficients p)) := (MasonGuardPacket.readPacket _ _).symm
  by_cases I : l≤k
  · rw [if_pos I]
    have X : Same (power h k) (M (power h l) (power h (k-l))) :=
      by
        have T := addPower h l (k-l)
        rwa [Nat.add_sub_of_le I] at T
    apply same_trans (RationalCancellationRead2330.quotientSame (M (power h k) a) (M (power h l) b)
      (M (power h (k-l)) a) b (Int.mul_ne_zero (powerNZ l) Q) Q ?_)
    · have E : Same (M (M (power h (k-l)) a) (inv b))
        (M (power h (k-l)) (M a (inv b))) := by simp [Same,RealLinear.mul,Int.mul_assoc]
      exact same_trans E (CubicTiltFTC.prod rfl (CubicTiltFTC.prod S rfl))
    · exact same_trans (CubicTiltFTC.prod (CubicTiltFTC.prod X rfl) rfl)
        (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  · rw [if_neg I]
    have X : Same (power h l) (M (power h k) (power h (l-k))) :=
      by
        have T := addPower h k (l-k)
        rwa [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge I))] at T
    apply same_trans (RationalCancellationRead2330.quotientSame (M (power h k) a) (M (power h l) b)
      a (M (power h (l-k)) b) (Int.mul_ne_zero (powerNZ l) Q) (Int.mul_ne_zero (powerNZ _) Q) ?_)
    · exact same_trans (CubicTiltFTC.prod S (invMul _ _ (powerNZ _) Q))
        (by simp [h,b,Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
    · exact same_trans (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
        (CubicTiltFTC.prod (CubicTiltFTC.prod X rfl) rfl).symm


def conventional (p q : Row) (l k : Nat) (x y : Value) : Value :=
  if l≤k then NamedSynchronized0020.normalized p q (k-l) x y
    else M (inv (power (disp x y) (l-k)))
      (M (FiniteHornerModulus.eval y (MasonGuardPacket.coefficients p)) (inv (read q y)))

open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center clip)
open MetricChart (Close)
open NamedGraph (Agree constant)
open NamedBivariatePolynomial0030 (evaluate)
open IsolatedPoleGuard0035 (Apart)
open CompletedPuncturedOuter0030 (SampleAway)
open SignedOrderCore (positive)

private theorem nz {v : Value} {n : Int} (A : RationalProgram.Away n v) : v.v≠0 := by
  intro K
  have V := v.pos
  rcases A with A|A <;> simp only [K,Int.neg_zero,Int.mul_zero] at A <;> omega

theorem eventual (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (HX : Center a b X) (HY : Center a b Y) (A : Apart X Y) (G : SampleAway q a b Y) :
    NamedIncrementTransport0045.EventuallySame a b X Y (conventional p q l k)
      (CompletedJointCorrection0135.netNormalized p q l k) := by
  obtain ⟨_,_,i,I⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) HX.1 HY.1 A 1
  obtain ⟨_,_,j,J⟩ := G
  refine ⟨max i j,fun t T x y WX WY CX CY => ?_⟩
  have U := I _ ⟨t,Nat.le_trans (Nat.le_max_left ..) T,x,y,WX,WY,CX,CY,rfl⟩
  have V := J y WY (clip (positive j)
    (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_right ..) T)) _) CY)
  have H : (disp x y).v≠0 := by
    intro Z
    exact nz U (by simp [power,RealLinear.mul,Z])
  exact (net p q l k x y H (nz V)).symm

theorem completedConventional (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (HX : Center a b X) (HY : Center a b Y) (A : Apart X Y) (G : SampleAway q a b Y)
    (C : Cauchy (evaluate a b (CompletedJointCorrection0135.netNormalized p q l k) X Y)) :
    Agree (evaluate a b (conventional p q l k) X Y)
      (evaluate a b (CompletedJointCorrection0135.netNormalized p q l k) X Y) :=
  NamedIncrementTransport0045.transport (eventual p q l k HX HY A G) C

#print axioms net
#print axioms completedConventional
end CoefficientPole.NetPowerRecode0135
