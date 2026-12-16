import QuadraticChangeWindow0305
import CancelledHoleAudit2325
set_option autoImplicit false
namespace CoefficientPole.QuadraticCriticalSplit0315
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open WindowSlope (le)
open CutAudit (lt)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd)
open CubicTiltFTC (prod)
open QuadraticChange0305 (secant jacobian change)
local notation "M" => RealLinear.mul

def critical (s c : Value) : Value := M (neg s) (RationalProgram.inv (add c c))

theorem balance (s c : Value) (C : c.v≠0) :
    Same (M (add (critical s c) (critical s c)) c) (neg s) := by
  have D : (add c c).v≠0 := by
    change c.v*c.d+c.v*c.d≠0
    have A := Int.mul_ne_zero C (Int.ne_of_gt c.pos)
    omega
  refine same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv (add c c) (neg s) D)
  simp only [critical,Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

theorem secantCentered (s c x y : Value) (C : c.v≠0) :
    Same (secant s c x y)
      (M (add (add x y) (neg (add (critical s c) (critical s c)))) c) := by
  have H : Same (M (add (add x y) (neg (add (critical s c) (critical s c)))) c)
      (secant s c x y) := by
    refine same_trans (QuadraticTiltFTC.dist (add x y) (add (critical s c) (critical s c)) c) ?_
    refine same_trans (carryAdd rfl (WindowPacket.neg_same (balance s c C))) ?_
    rw [OrientedCut.involution,Spike.Stack.symV]
    rfl
  exact H.symm

theorem stationary (s c : Value) (C : c.v≠0) : Same (jacobian s c (critical s c)) (atom 0) := by
  refine same_trans (secantCentered s c _ _ C) ?_
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,neg,atom,Int.mul_zero,Int.zero_mul,Int.neg_mul]
  rw [Int.add_right_neg,Int.zero_mul,Int.zero_mul]

private theorem centeredNum {x y z : Value} :
    (add (add x y) (neg (add z z))).v =
      z.d * ((x.v*z.d-z.v*x.d)*y.d+(y.v*z.d-z.v*y.d)*x.d) := by
  simp only [add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,
    Int.mul_neg,Int.neg_add,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  omega

private theorem lt_le {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  open SignedOrderCore PairArithmetic in
  have f := ltScale z.pos p
  open SignedOrderCore PairArithmetic in
  have g := scale x.pos q
  open SignedOrderCore PairArithmetic in
  apply ltUnscale y.pos
  open SignedOrderCore PairArithmetic in
  simp only [slide,timesComm,switch] at f g ⊢
  exact Int.lt_of_lt_of_le f g

private theorem le_lt {x y z : Value} (p : le x y) (q : lt y z) : lt x z := by
  open SignedOrderCore PairArithmetic in
  have f := scale z.pos p
  open SignedOrderCore PairArithmetic in
  have g := ltScale x.pos q
  open SignedOrderCore PairArithmetic in
  apply ltUnscale y.pos
  open SignedOrderCore PairArithmetic in
  simp only [slide,timesComm,switch] at f g ⊢
  exact Int.lt_of_le_of_lt f g

theorem leftNumerator {x y z : Value} (XY : lt x y) (Y : le y z) :
    (add (add x y) (neg (add z z))).v<0 := by
  have XW := lt_le XY Y
  rw [centeredNum]
  apply Int.mul_neg_of_pos_of_neg z.pos
  exact Int.add_neg_of_neg_of_nonpos
    (Int.mul_neg_of_neg_of_pos (Int.sub_neg_of_lt XW) y.pos)
    (Int.mul_nonpos_of_nonpos_of_nonneg (Int.sub_nonpos_of_le Y) (Int.le_of_lt x.pos))

theorem rightNumerator {x y z : Value} (XY : lt x y) (X : le z x) :
    0<(add (add x y) (neg (add z z))).v := by
  have YW : lt z y := le_lt X XY
  rw [centeredNum]
  apply Int.mul_pos z.pos
  exact Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.sub_nonneg_of_le X) (Int.le_of_lt y.pos))
    (Int.mul_pos (Int.sub_pos_of_lt YW) x.pos)

private theorem sign {u v : Value} (E : Same u v) :
    (0<u.v ↔ 0<v.v) ∧ (u.v<0 ↔ v.v<0) := by
  have P (u v : Value) (E : Same u v) : (0<u.v → 0<v.v) ∧ (u.v<0 → v.v<0) := by
    constructor
    · intro H
      have T : 0<v.v*u.d := E ▸ Int.mul_pos H v.pos
      exact Int.lt_of_not_ge (fun K => Int.not_le_of_gt T
        (Int.mul_nonpos_of_nonpos_of_nonneg K (Int.le_of_lt u.pos)))
    · intro H
      have T : v.v*u.d<0 := E ▸ Int.mul_neg_of_neg_of_pos H v.pos
      exact Int.lt_of_not_ge (fun K => Int.not_le_of_gt T
        (Int.mul_nonneg K (Int.le_of_lt u.pos)))
  exact ⟨⟨(P u v E).1,(P v u E.symm).1⟩,⟨(P u v E).2,(P v u E.symm).2⟩⟩

theorem convex (r s c : Value) (C : 0<c.v) :
    (∀ x y, lt x y → le y (critical s c) → lt (change r s c y) (change r s c x)) ∧
    (∀ x y, lt x y → le (critical s c) x → lt (change r s c x) (change r s c y)) := by
  have C0 := Int.ne_of_gt C
  constructor
  · intro x y XY Y
    have A := leftNumerator XY Y
    have B : (add (add y x) (neg (add (critical s c) (critical s c)))).v<0 := by
      rwa [Spike.Stack.symV y x]
    exact QuadraticChange0305.strictlyReverse r s c XY
      ((sign (secantCentered s c y x C0)).2.mpr (Int.mul_neg_of_neg_of_pos B C))
  · intro x y XY X
    exact QuadraticChange0305.strictly r s c XY ((sign (secantCentered s c x y C0)).1.mpr
      (Int.mul_pos (rightNumerator XY X) C))

theorem concave (r s c : Value) (C : c.v<0) :
    (∀ x y, lt x y → le y (critical s c) → lt (change r s c x) (change r s c y)) ∧
    (∀ x y, lt x y → le (critical s c) x → lt (change r s c y) (change r s c x)) := by
  have C0 := Int.ne_of_lt C
  constructor
  · intro x y XY Y
    exact QuadraticChange0305.strictly r s c XY ((sign (secantCentered s c x y C0)).1.mpr
      (Int.mul_pos_of_neg_of_neg (leftNumerator XY Y) C))
  · intro x y XY X
    have A := rightNumerator XY X
    have B : 0<(add (add y x) (neg (add (critical s c) (critical s c)))).v := by
      rwa [Spike.Stack.symV y x]
    exact QuadraticChange0305.strictlyReverse r s c XY ((sign (secantCentered s c y x C0)).2.mpr
      (Int.mul_neg_of_pos_of_neg B C))

#print axioms stationary
#print axioms secantCentered
#print axioms convex
#print axioms concave
end CoefficientPole.QuadraticCriticalSplit0315
