import RationalJetResidual0055
set_option autoImplicit false
namespace CoefficientPole.GeometricNames0100
open ModulusZone (Value)
open RelationalTail (Family Late Supply Sep)
open MovingWindow (Near)
open MetricChart (Close)
open SquarefreeGuardTransfer (mag)
open RationalShiftFactor0000 (power)
open SignedOrderCore (positive)

private theorem pow2Pos (n : Nat) : (0:Int)<2^n := by
  induction n with
  | zero => decide
  | succ n I => rw [Int.pow_succ]; exact Int.mul_pos I (by decide)

private theorem pow2Linear (n : Nat) : Int.ofNat n+1 ≤ (2:Int)^n := by
  induction n with
  | zero => decide
  | succ n I =>
    have P : 1 ≤ (2:Int)^n := Int.add_one_le_iff.mpr (pow2Pos n)
    have E := Int.add_le_add I P
    rw [Int.pow_succ]
    change Int.ofNat n+1+1 ≤ _
    rw [show (2:Int)^n * 2=(2:Int)^n*(1+1) from rfl,Int.mul_add]; simpa only [Int.mul_one] using E

theorem eventualScale {j L : Int} (J : 0<j) (L0 : 0<L) :
    ∃ n : Nat, ∀ m, n≤m → j*L < (2:Int)^m := by
  obtain ⟨i,E⟩ := SignedOrderCore.oneRep (Int.mul_pos J L0)
  change j*L=Int.ofNat i+1 at E
  refine ⟨i+1,fun m M => ?_⟩
  have D : Int.ofNat i+1 ≤ Int.ofNat m := Int.ofNat_le.mpr M
  rw [E]
  exact Int.lt_of_lt_of_le (Int.lt_of_le_of_lt D
    (by simpa only [Int.add_zero] using Int.add_lt_add_left (by decide : (0:Int)<1) (Int.ofNat m)))
    (pow2Linear m)

def Error (n : Nat) (L : Int) (u v : Value) : Prop :=
  (2:Int)^n * mag (v.v*u.d-u.v*v.d) ≤ L*(u.d*v.d)

theorem closePair {u v : Value} {n : Nat} {j L : Int} (J : 0<j)
    (P : j*L < (2:Int)^n) (E : Error n L u v) : Near j u v := by
  let S := u.d*v.d
  let D := v.v*u.d-u.v*v.d
  have SP : 0<S := Int.mul_pos u.pos v.pos
  have N : ¬S≤j*mag D := by
    intro N
    have A := Int.mul_le_mul_of_nonneg_left N (Int.le_of_lt (pow2Pos n))
    have B := Int.mul_le_mul_of_nonneg_left E (Int.le_of_lt J)
    have C := Int.lt_of_le_of_lt
      (Int.le_trans A (show (2:Int)^n*(j*mag D)≤(j*L)*S from by
        rw [show (2:Int)^n*(j*mag D)=j*((2:Int)^n*mag D) by ac_rfl,Int.mul_assoc]
        exact B))
      (Int.mul_lt_mul_of_pos_right P SP)
    exact Int.lt_irrefl _ (by simpa only [Int.mul_comm] using C)
  constructor
  · intro H
    have Dp : 0<D := (SignedOrderCore.gap _ _).mp (RelationalTail.pos J H)
    have Dm : mag D=D := Int.natAbs_of_nonneg (Int.le_of_lt Dp)
    exact N (Dm.symm ▸ H)
  · intro H
    have Dn : 0< -D := by
      rw [Int.neg_sub]
      exact (SignedOrderCore.gap _ _).mp (RelationalTail.pos J H)
    have Dm : mag D= -D := by
      unfold mag
      rw [←Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (Int.le_of_lt Dn)
    apply N
    rw [Dm]
    change v.d*u.d≤j*(u.v*v.d-v.v*u.d) at H
    simpa only [S,D,Int.neg_sub,Int.mul_comm v.d u.d] using H

/-- A single uniform geometric bound turns arbitrary names into an eventual
    Close claim. Their sampling cutoffs may depend on n, and no sequence of
    chosen readings or double limit exchange is imposed. -/
theorem converge (F : Nat → Family) (G : Family) {L : Int} (P : 0<L)
    (E : ∀ n, ∃ i, ∀ u v, Late (F n) i u → Late G i v → Error n L u v) :
    ∀ j : Int, 0<j → ∃ n : Nat, ∀ m, n≤m → Close j (F m) G := by
  intro j J
  obtain ⟨n,N⟩ := eventualScale J P
  refine ⟨n,fun m M => ?_⟩
  obtain ⟨i,I⟩ := E m
  exact ⟨i,fun u v H K => closePair J (N m M) (I u v H K)⟩

/-- Integer-stock geometric power decay directly from |h| ≤ 1/2. -/
theorem halfPower (h : Value) (H : 2*mag h.v≤h.d) (n : Nat) :
    (2:Int)^n*mag (power h n).v≤(power h n).d := by
  have magMul (x y : Int) : mag (x*y)=mag x*mag y := by
    unfold mag
    rw [Int.natAbs_mul]
    exact Int.ofNat_mul _ _
  induction n with
  | zero => change (1:Int)≤1; decide
  | succ n I =>
    change (2:Int)^(n+1)*mag (h.v*(power h n).v)≤h.d*(power h n).d
    rw [Int.pow_succ,magMul]
    calc
      _ = (2*mag h.v)*((2:Int)^n*mag (power h n).v) := by ac_rfl
      _ ≤ h.d*((2:Int)^n*mag (power h n).v) := Int.mul_le_mul_of_nonneg_right H
        (Int.mul_nonneg (Int.le_of_lt (pow2Pos n)) (Int.ofNat_zero_le _))
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left I (Int.le_of_lt h.pos)

#print axioms halfPower
#print axioms eventualScale
#print axioms closePair
#print axioms converge
end CoefficientPole.GeometricNames0100
