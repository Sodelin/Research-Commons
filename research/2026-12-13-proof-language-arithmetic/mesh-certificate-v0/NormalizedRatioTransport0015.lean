import NamedLeadingBivariate0010
import RationalShiftFactor0000
import PoleNormalization0000
set_option autoImplicit false
namespace CoefficientPole.NormalizedRatioTransport0015
open ModulusZone (Value)
open RationalProgram (Away inv)
open FiniteIntervalBounds (Bounded)
open MovingWindow (Near)
open AdjacentSplice (Same same_trans)
open SignedOrderCore (mulPos positive)
local notation:70 a " ⊗ " b => RealLinear.mul a b

/-- Explicit tolerances for comparing the actual normalized ratio and
    its controlled symbolic counterpart, once their denominator reads are close. -/
theorem quotientNear {u v s t : Value} {j k L : Int} (J : 0<j) (K : 0<k) (A : 0<L)
    (U : Away k u) (V : Away k v) (B : Bounded L s)
    (E : Near (((2*j)*L)*(k*k)) u v) (N : Near ((2*j)*k) s t) :
    Near j ((inv u) ⊗ s) ((inv v) ⊗ t) := by
  have JP := mulPos (mulPos (positive 1) J) A
  exact FiniteProductModulus.bounded_product_near J (RationalProgram.inv_box K V) B
    (RationalProgram.inv_near K U V E) N

theorem normalizedAlias {h n d : Value} {m : Nat} (D : d.v≠0)
    (H : (RationalShiftFactor0000.power h m).v≠0) :
    Same (RationalShiftFactor0000.power h m ⊗ (n ⊗ inv d))
      (n ⊗ inv (d ⊗ inv (RationalShiftFactor0000.power h m))) := by
  let w := RationalShiftFactor0000.power h m
  have P : Away w.d w := by
    apply (SquarefreeGuardTransfer.away_mag w.pos).mpr
    have A : 1≤SquarefreeGuardTransfer.mag w.v := Int.ofNat_le.mpr (Int.natAbs_pos.mpr H)
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left A (Int.le_of_lt w.pos)
  have E : Same (w ⊗ (d ⊗ inv w)) (d ⊗ (w ⊗ inv w)) := by
    unfold Same RealLinear.mul
    dsimp only
    ac_rfl
  have R : Same (d ⊗ MovingWindow.atom 1) d := by
    simp [Same,RealLinear.mul,MovingWindow.atom]
  exact PoleNormalization0000.normalize
    (same_trans E (same_trans (CubicTiltFTC.prod rfl (RationalProgram.inv_exact w.pos P)) R)).symm D

#print axioms quotientNear
#print axioms normalizedAlias
end CoefficientPole.NormalizedRatioTransport0015
