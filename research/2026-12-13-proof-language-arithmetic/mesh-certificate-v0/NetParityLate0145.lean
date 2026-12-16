import NetPowerRecode0135
import LaurentNetParity0135
set_option autoImplicit false
namespace CoefficientPole.NetParityLate0145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Cauchy)
open NamedContinuity (Center clip)
open NamedGraph (Agree constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open AdjacentSplice (Same same_trans)
open NamedBivariatePolynomial0030 (evaluate)
open IsolatedPoleGuard0035 (Apart)
open CompletedPuncturedOuter0030 (SampleAway)
open CompletedJointCorrection0135 (netNormalized)
open LaurentNetParity0135 (paired multiplier count)
open NetPowerRecode0135 (conventional)
open SymbolicResidual0015 (disp)
open MasonGuardRational (read)
open MasonGuardPacket (readPacket coefficients)
open RationalProgram (inv Away)
open SignedOrderCore (positive)
open NamedIncrementTransport0045 (EventuallySame)

private theorem branch (p q : Row) (l k : Nat) (x y : Value) :
    Same (conventional p q l k x y) (paired p q l k x y) := by
  unfold conventional paired multiplier count
  have V := WindowPacket.inv_same (readPacket q y).symm
  by_cases H : l≤k
  · rw [if_pos H,if_pos H,Nat.sub_eq_zero_of_le H,Nat.add_zero]
    exact CubicTiltFTC.prod rfl (CubicTiltFTC.prod rfl V)
  · rw [if_neg H,if_neg H,Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge H)),Nat.zero_add]
    exact CubicTiltFTC.prod rfl (CubicTiltFTC.prod rfl V)

theorem pointwise (p q : Row) (l k : Nat) (x y : Value)
    (H : (disp x y).v ≠ 0) (D : (read q y).v ≠ 0) :
    Same (netNormalized p q l k x y) (paired p q l k x y) :=
  same_trans (NetPowerRecode0135.net p q l k x y H D) (branch p q l k x y)

private theorem nz {v : Value} {n : Int} (A : Away n v) : v.v≠0 := by
  intro K
  have V := v.pos
  rcases A with A|A <;> simp only [K,Int.neg_zero,Int.mul_zero] at A <;> omega

theorem fixedCutoff (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (HX : Center a b X) (HY : Center a b Y) (A : Apart X Y) (G : SampleAway q a b Y) :
    ∃ s : Nat, ∀ x y, InWindow x a b → InWindow y a b →
      Close (Int.ofNat s+1) X (constant x) → Close (Int.ofNat s+1) Y (constant y) →
      Same (netNormalized p q l k x y) (paired p q l k x y) := by
  obtain ⟨_,m,_,MP,D⟩ := CompletedDisplacementMargin0115.readings HX.1 HY.1 A
  obtain ⟨i,I⟩ := SignedOrderCore.oneRep MP
  change m = Int.ofNat i+1 at I
  obtain ⟨_,_,j,J⟩ := G
  refine ⟨max i j,fun x y WX WY CX CY => ?_⟩
  have Ii : m≤Int.ofNat (max i j)+1 := I ▸ Int.add_le_add_right
    (Int.ofNat_le.mpr (Nat.le_max_left i j)) 1
  have Jj := Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_right i j)) 1
  exact pointwise p q l k x y (nz (D x y (clip MP Ii CX) (clip MP Ii CY)))
    (nz (J y WY (clip (positive j) Jj CY)))

theorem eventualPaired (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (HX : Center a b X) (HY : Center a b Y) (A : Apart X Y) (G : SampleAway q a b Y) :
    EventuallySame a b X Y (paired p q l k) (netNormalized p q l k) := by
  obtain ⟨s,S⟩ := fixedCutoff p q l k HX HY A G
  refine ⟨s,fun t T x y WX WY CX CY => ?_⟩
  have E := Int.add_le_add_right (Int.ofNat_le.mpr T) 1
  exact (S x y WX WY (clip (positive s) E CX) (clip (positive s) E CY)).symm

theorem agreePaired (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (HX : Center a b X) (HY : Center a b Y) (A : Apart X Y) (G : SampleAway q a b Y)
    (C : Cauchy (evaluate a b (netNormalized p q l k) X Y)) :
    Agree (evaluate a b (paired p q l k) X Y) (evaluate a b (netNormalized p q l k) X Y) :=
  NamedIncrementTransport0045.transport (eventualPaired p q l k HX HY A G) C

#print axioms pointwise
#print axioms fixedCutoff
#print axioms eventualPaired
#print axioms agreePaired
end CoefficientPole.NetParityLate0145
