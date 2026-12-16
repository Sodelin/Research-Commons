import LaurentMagnitude0145
import NetParityLate0145
set_option autoImplicit false
namespace CoefficientPole.LaurentRawMagnitude0145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open CompletedJointCorrection0135 (netNormalized)
open LaurentNetParity0135 (paired multiplier count)
open LaurentMagnitude0145 (direct inverse)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open SquarefreeGuardTransfer (mag same_away away_mag)
open RationalProgram (Away inv)
open FiniteIntervalBounds (Bounded)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open QuotientPacket (val)
open MasonGuardPacket (coefficients)
local notation "M" => RealLinear.mul

def raw (p q : Row) (y : Value) : Value := val (coefficients p) (coefficients q) y

def size (l k : Nat) (x y : Value) : Value := power (disp x y) (count l k)

private theorem boundedOfMag {s : Value} {L : Int} (U : mag s.v≤L*s.d) : Bounded L s := by
  have V := Int.le_natAbs (a := -s.v)
  rw [Int.natAbs_neg] at V
  have T : -s.v≤L*s.d := Int.le_trans V U
  exact RationalProgram.box.mpr ⟨by omega,Int.le_trans Int.le_natAbs U⟩

/-- Actual original quotient, both net-exponent branches. For l=k the
    inverse branch uses the unit factor, so these are plain bounds. -/
theorem pointwise (p q : Row) (l k : Nat) (x y : Value) {n L : Int}
    (N : 0<n) (H : (disp x y).v≠0) (D : (read q y).v≠0)
    (A : (netNormalized p q l k x y).d ≤ n*mag (netNormalized p q l k x y).v)
    (B : mag (netNormalized p q l k x y).v ≤ L*(netNormalized p q l k x y).d) :
    let e := raw p q y
    let h := size l k x y
    (l≤k → h.d*e.d ≤ n*mag e.v*mag h.v ∧ mag e.v*mag h.v ≤ L*h.d*e.d) ∧
    (k<l → mag h.v*e.d ≤ n*mag e.v*h.d ∧ mag e.v*h.d ≤ L*mag h.v*e.d) := by
  let e := raw p q y
  let h := size l k x y
  let s := netNormalized p q l k x y
  have R := NetParityLate0145.pointwise p q l k x y H D
  have G : Away n s := (away_mag N).mpr A
  have C : Bounded L s := boundedOfMag B
  constructor
  · intro K
    apply inverse N G C
    change Same (M h e) s
    exact (same_trans R (show Same (paired p q l k x y) (M h e) by unfold paired multiplier h size e raw; rw [if_pos K]; rfl)).symm
  · intro K
    apply direct N G C
    have T : Same s (M (inv h) e) := same_trans R (by unfold paired multiplier; rw [if_neg (by omega : ¬l≤k)]; rfl)
    refine same_trans (CancelledHoleAudit2325.cancel_mul_inv h e
      (RationalJetRemainder0055.powerNonzero _ H _)).symm (same_trans ?_ (prod rfl T.symm))
    change Same (M (M h e) (inv h)) (M h (M (inv h) e))
    simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms pointwise
end CoefficientPole.LaurentRawMagnitude0145
