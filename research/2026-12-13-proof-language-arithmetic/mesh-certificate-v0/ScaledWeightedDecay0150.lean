import ScaledPowerBound0100
import CofinalError0105
set_option autoImplicit false
namespace CoefficientPole.ScaledWeightedDecay0150
open ModulusZone (Value)
open SquarefreeGuardTransfer (mag)
open RationalShiftFactor0000 (power)
open GeometricNames0100 (Error)
open RelationalTail (Family Late Cauchy)
open MetricChart (Close)
open MovingWindow (atom)
local notation "M" => RealLinear.mul

private theorem twoPos (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n I => rw [Int.pow_succ]; exact Int.mul_pos I (by decide)

private theorem linearLePower (n : Nat) : Int.ofNat n+1≤(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n I =>
    have P : 1≤(2:Int)^n := twoPos n
    have Q := Int.add_le_add I P
    rw [Int.pow_succ]
    change Int.ofNat n+1+1≤_
    rw [show (2:Int)^n*2=(2:Int)^n*(1+1) from rfl,Int.mul_add,Int.mul_one]
    exact Q

/-- One full geometric factor pays for the linear derivative weight. -/
theorem absorb {x z L : Int} (j : Nat) (L0 : 0≤L) (Z0 : 0≤z)
    (H : (2:Int)^j*((2:Int)^j*x)≤(L*(Int.ofNat j+1))*z) :
    (2:Int)^j*x≤L*z := by
  apply Int.le_of_mul_le_mul_left _ (twoPos j)
  calc
    _ ≤ (L*(Int.ofNat j+1))*z := H
    _ ≤ (L*(2:Int)^j)*z := Int.mul_le_mul_of_nonneg_right
      (Int.mul_le_mul_of_nonneg_left (linearLePower j) L0) Z0
    _ = _ := by ac_rfl

theorem convert {u v : Value} {L : Int} (L0 : 0≤L) (j : Nat)
    (H : (2:Int)^j*((2:Int)^j*mag (v.v*u.d-u.v*v.d))≤(L*(Int.ofNat j+1))*(u.d*v.d)) :
    Error j L u v :=
  absorb j L0 (Int.le_of_lt (Int.mul_pos u.pos v.pos)) H

private theorem scaledPowNum (h : Value) (j : Nat) :
    mag (power (M (atom 2) h) j).v=(2:Int)^j*mag (power h j).v := by
  induction j with
  | zero => rfl
  | succ j I =>
    change mag ((2*h.v)*(power (M (atom 2) h) j).v)=
      2^(j+1)*mag (h.v*(power h j).v)
    rw [ScaledPowerBound0100.magMul,ScaledPowerBound0100.magMul 2,I,Int.pow_succ,
      ScaledPowerBound0100.magMul]
    have E : mag (2:Int)=2 := rfl
    rw [E]
    ac_rfl

private theorem scaledPowDen (h : Value) (j : Nat) :
    (power (M (atom 2) h) j).d=(power h j).d := by
  induction j with
  | zero => rfl
  | succ j I =>
    change (1*h.d)*(power (M (atom 2) h) j).d=h.d*(power h j).d
    rw [Int.one_mul,I]

/-- With a quarter-radius, the derivative's linear growth factor can
    be absorbed while keeping the same half-geometric decay index. -/
theorem weighted (h r : Value) (C L : Int) (j : Nat) (C0 : 0≤C) (L0 : 0≤L)
    (H : 4*C*mag h.v≤h.d)
    (R : mag r.v≤((L*(Int.ofNat j+1))*C^j)*r.d) :
    (2:Int)^j*mag (M (power h j) r).v≤L*(M (power h j) r).d := by
  let z := M (atom 2) h
  have HC : 2*C*mag z.v≤z.d := by
    change 2*C*mag (2*h.v)≤1*h.d
    rw [ScaledPowerBound0100.magMul,Int.one_mul,(show mag (2:Int)=2 from rfl)]
    exact (show 2*C*(2*mag h.v)=4*C*mag h.v by
      rw [show (4:Int)=2*2 from rfl]; ac_rfl) ▸ H
  have Z := ScaledPowerBound0100.scaled z r C (L*(Int.ofNat j+1)) j C0
    (Int.mul_nonneg L0 (Int.add_nonneg (Int.ofNat_zero_le j) (by decide))) HC R
  change (2:Int)^j*mag ((power z j).v*r.v)≤
    (L*(Int.ofNat j+1))*((power z j).d*r.d) at Z
  rw [ScaledPowerBound0100.magMul,scaledPowNum,scaledPowDen] at Z
  apply absorb j L0 (Int.le_of_lt (M (power h j) r).pos)
  change (2:Int)^j*((2:Int)^j*mag ((power h j).v*r.v))≤
    (L*(Int.ofNat j+1))*((power h j).d*r.d)
  rw [ScaledPowerBound0100.magMul]
  simpa only [Int.mul_assoc] using Z

/-- A linear weight over quarter-geometric error still gives cofinal
    convergence under the same completion contracts. -/
theorem cofinal (F : Nat → Family) (G : Family) (CF : ∀ m, Cauchy (F m)) (CG : Cauchy G)
    {L : Int} (L0 : 0<L)
    (H : ∀ m i, ∃ u v, Late (F m) i u ∧ Late G i v ∧
      (2:Int)^m*((2:Int)^m*mag (v.v*u.d-u.v*v.d))≤(L*(Int.ofNat m+1))*(u.d*v.d)) :
    ∀ j : Int, 0<j → ∃ n : Nat, ∀ m, n≤m → Close j (F m) G :=
  CofinalError0105.converge F G CF CG L0 (fun m i =>
    let ⟨u,v,U,V,E⟩ := H m i
    ⟨u,v,U,V,convert (Int.le_of_lt L0) m E⟩)


open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)

/-- Package an exact weighted residual as a completion-ready Error. -/
theorem exactRemainder (u v h r : Value) (C L : Int) (j : Nat)
    (C0 : 0≤C) (L0 : 0≤L) (H : 4*C*mag h.v≤h.d)
    (R : mag r.v≤((L*(Int.ofNat j+1))*C^j)*r.d)
    (S : Same v (add u (M (power h j) r))) : Error j L u v := by
  let e := M (power h j) r
  have T : (2:Int)^j*mag e.v≤L*e.d := weighted h r C L j C0 L0 H R
  have Q : Same (add v (neg u)) e := by
    have T := GaugeReplay.carryAdd S (show Same (neg u) (neg u) from rfl)
    exact same_trans T (by
      change Same (add (add u e) (neg u)) e
      simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,
        Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega)
  have E := SquarefreeGuardTransfer.same_mag Q
  change mag (v.v*u.d + -u.v*v.d)*e.d = mag e.v*(v.d*u.d) at E
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d] at E
  unfold Error
  apply Int.le_of_mul_le_mul_right _ e.pos
  rw [Int.mul_assoc,E]
  have W := Int.mul_le_mul_of_nonneg_right T (Int.le_of_lt (Int.mul_pos u.pos v.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using W

#print axioms absorb
#print axioms convert
#print axioms weighted
#print axioms cofinal
#print axioms exactRemainder
end CoefficientPole.ScaledWeightedDecay0150
