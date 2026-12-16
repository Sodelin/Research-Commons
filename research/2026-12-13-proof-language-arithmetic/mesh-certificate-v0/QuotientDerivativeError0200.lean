import ScaledWeightedDecay0150
import DifferentiatedResidualTransfer0150
set_option autoImplicit false
namespace CoefficientPole.QuotientDerivativeError0200
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalShiftFactor0000 (power)
open RationalProgram (inv Away)
open SquarefreeGuardTransfer (mag)
open FiniteIntervalBounds (Bounded bounded_mul bounded_add)
local notation "M" => RealLinear.mul

private theorem negSame {a b : Value} (H : Same a b) : Same (neg a) (neg b) := by
  unfold Same OrientedCut.neg at *
  dsimp only at *
  rw [Int.neg_mul,Int.neg_mul,H]

private theorem boundNeg {x : Value} {B : Int} (H : Bounded B x) : Bounded B (neg x) := by
  obtain ⟨A,U⟩ := H
  change -B*x.d≤x.v*1 at A
  change x.v*1≤B*x.d at U
  change -B*x.d≤-x.v*1 ∧ -x.v*1≤B*x.d
  simp only [Int.mul_one,Int.neg_mul] at *
  exact ⟨Int.neg_le_neg U,by simpa only [Int.neg_neg] using Int.neg_le_neg A⟩

private theorem nz {b : Value} {k : Int} (K : 0<k) (D : Away k b) : b.v≠0 := by
  intro E
  have H := (SquarefreeGuardTransfer.away_mag K).mp D
  simp [E,mag] at H
  exact Int.not_le_of_gt b.pos H

private theorem divideResidual (b u v w h : Value) (j : Nat) (N : b.v≠0)
    (E : Same (add (M b u) (neg v)) (M (power h j) w)) :
    Same (M v (inv b)) (add u (M (power h j) (M (neg w) (inv b)))) := by
  let t := power h j
  have C : Same v (add (M b u) (neg (M t w))) := by
    have P : Same (add (M b u) (neg (add (M b u) (neg v)))) v := by
      simp only [Same,add,AdjacentSplice.plus,neg,RealLinear.mul,Int.neg_add,Int.neg_neg,Int.neg_mul,Int.mul_neg,
        Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]; omega
    exact same_trans P.symm (carryAdd rfl (negSame E))
  have D : Same (M (add (M b u) (neg (M t w))) (inv b))
      (add (M (M b u) (inv b)) (M t (M (neg w) (inv b)))) := by
    simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,neg,Int.neg_mul,Int.mul_neg,
      Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  exact same_trans (prod C rfl) (same_trans D (carryAdd (CancelledHoleAudit2325.cancel_mul_inv b u N) rfl))

/-- A cleared first-order discrepancy, its weighted residual bound and
    a guard on the quotient-rule denominator suffice for geometric error. -/
theorem geometric (b u v w h : Value) (j : Nat) {k C L : Int}
    (K : 0<k) (G : Away k b) (C0 : 0≤C) (L0 : 0≤L)
    (W : Bounded ((L*(Int.ofNat j+1))*C^j) w)
    (H : 4*C*mag h.v≤h.d)
    (E : Same (add (M b u) (neg v)) (M (power h j) w)) :
    GeometricNames0100.Error j (L*k) u (M v (inv b)) := by
  have LP : 0≤(L*(Int.ofNat j+1))*C^j :=
    Int.mul_nonneg (Int.mul_nonneg L0 (Int.add_nonneg (Int.ofNat_zero_le _) (by decide))) (Int.pow_nonneg C0)
  have B := bounded_mul LP (Int.le_of_lt K) (boundNeg W) (RationalProgram.inv_box K G)
  have BM := BoundedPoleError0000.boundMag B
  rw [show ((L*(Int.ofNat j+1))*C^j)*k=(((L*k)*(Int.ofNat j+1))*C^j) by ac_rfl] at BM
  exact ScaledWeightedDecay0150.exactRemainder _ _ _ _ C (L*k) j C0
    (Int.mul_nonneg L0 (Int.le_of_lt K)) H BM (divideResidual b u v w h j (nz K G) E)

private theorem budgetArith (A D E T t c : Int)
    (A0 : 0≤A) (D0 : 0≤D) (E0 : 0≤E) (T0 : 0≤T) (C0 : 0≤c) (t1 : 1≤t) :
    A*(t*(E*c)+1*(T*c))+(1*(E*c))*D≤(A*(E+T)+D*E)*t*c := by
  have P := Int.mul_le_mul_of_nonneg_right t1 (Int.mul_nonneg T0 C0)
  have Q := Int.mul_le_mul_of_nonneg_right t1 (Int.mul_nonneg (Int.mul_nonneg E0 C0) D0)
  calc
    _ ≤ A*(t*(E*c)+t*(T*c))+t*(E*c*D) := by
      rw [Int.one_mul (E*c)]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.add_le_add_left P _) A0)
        (by simpa only [Int.one_mul] using Q)
    _ = _ := by simp only [Int.mul_add,Int.add_mul]; ac_rfl

/-- Combine the three product-rule residual terms with one linear
    geometric budget. Neither residual is asserted to be zero. -/
theorem residualBudget (b b' h r r' : Value) (j : Nat) {C A D E T : Int}
    (C0 : 0≤C) (A0 : 0≤A) (D0 : 0≤D) (E0 : 0≤E) (T0 : 0≤T)
    (B : Bounded A b) (BD : Bounded D b') (H : Bounded 1 h)
    (R : Bounded (E*C^j) r) (RD : Bounded (T*C^j) r') :
    Bounded (((A*(E+T)+D*E)*(Int.ofNat j+1))*C^j)
      (add (M b (add (M (atom (Int.ofNat (j+1))) r) (M h r')))
        (neg (M (M h r) b'))) := by
  let t : Int := Int.ofNat j+1
  let c := C^j
  have t1 : 1≤t := Int.le_add_of_nonneg_left (Int.ofNat_zero_le _)
  have t0 := Int.le_trans (by decide : (0:Int)≤1) t1
  have c0 : 0≤c := Int.pow_nonneg C0
  have e0 := Int.mul_nonneg E0 c0
  have f0 := Int.mul_nonneg T0 c0
  have bt : Bounded t (atom (Int.ofNat (j+1))) := by
    change -t*1 ≤ t*1 ∧ t*1 ≤ t*1
    rw [Int.mul_one,Int.mul_one]
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg t0) t0,Int.le_refl _⟩
  have R1 := bounded_mul t0 e0 bt R
  have R2 := bounded_mul (by decide : (0:Int)≤1) f0 H RD
  have R3 := bounded_mul A0 (Int.add_nonneg (Int.mul_nonneg t0 e0) (Int.mul_nonneg (by decide) f0))
    B (bounded_add R1 R2)
  have R4 := boundNeg (bounded_mul (Int.mul_nonneg (by decide) e0) D0
    (bounded_mul (by decide : (0:Int)≤1) e0 H R) BD)
  have U := bounded_add R3 R4
  have X := budgetArith A D E T t c A0 D0 E0 T0 c0 t1
  obtain ⟨UL,UU⟩ := U
  have XP : 0≤(add (M b (add (M (atom (Int.ofNat (j+1))) r) (M h r')))
        (neg (M (M h r) b'))).d := Int.le_of_lt (ModulusZone.Value.pos _)
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.neg_le_neg X) XP) UL,
    Int.le_trans UU (Int.mul_le_mul_of_nonneg_right X XP)⟩

#print axioms residualBudget
#print axioms geometric
end CoefficientPole.QuotientDerivativeError0200
