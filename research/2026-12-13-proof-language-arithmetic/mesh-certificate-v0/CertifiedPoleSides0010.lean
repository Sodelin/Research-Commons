import PoleRateSign0010
import TwoSidedRationalSupply0010
set_option autoImplicit false
namespace CoefficientPole.CertifiedPoleSides0010
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MovingWindow (atom)
open WindowOscillation (InWindow)
open RationalShiftFactor0000 (shifted order quotient power)
open SquarefreeGuardTransfer (mag)

def coefficient (p q : Row) (r : Value) (n : Nat) :=
  QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)

def normalized (p q : Row) (r : Value) (n : Nat) (h : Value) :=
  RealLinear.mul (power h n) (RealLinear.mul (read p (EndpointMotion.add r h))
    (RationalProgram.inv (read q (EndpointMotion.add r h))))

/-- The two-sided normalized estimate is inhabited at every precision:
    neither side is merely an implication about an empty sample family. -/
theorem atEveryPrecision (p q : Row) (r : Value) (n : Nat)
    (N : order q r=some n) (P : (read p r).v≠0) {j : Int} (J : 0<j) :
    let C := coefficient p q r n
    (∃ h, h.v<0 ∧ j*mag h.v<h.d ∧ PoleRateSign0010.Compare (normalized p q r n h) C) ∧
    (∃ h, 0<h.v ∧ j*mag h.v<h.d ∧ PoleRateSign0010.Compare (normalized p q r n h) C) := by
  let C := coefficient p q r n
  obtain ⟨a,b,L,A,B,_,E⟩ := PoleRateSign0010.twoSidedCompare p q r n N P
  let k := max j (2*(L*C.d))
  have K : 0<k := Int.lt_of_lt_of_le J (Int.le_max_left _ _)
  obtain ⟨⟨x,I,H,X⟩,⟨y,W,G,Y⟩⟩ := TwoSidedRationalSupply0010.twoSidedArbitrary A B K
  have M (h : Value) (F : k*mag h.v<h.d) : j*mag h.v<h.d ∧ 2*(L*mag h.v*C.d)<h.d := by
    have T : 0≤mag h.v := Int.ofNat_zero_le _
    refine ⟨Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..) T) F,?_⟩
    rw [show 2*(L*mag h.v*C.d)=(2*(L*C.d))*mag h.v by ac_rfl]
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_max_right ..) T) F
  exact ⟨⟨x,H,(M _ X).1,E x I (Int.ne_of_lt H) (M _ X).2⟩,
    ⟨y,G,(M _ Y).1,E y W (Int.ne_of_gt G) (M _ Y).2⟩⟩

#print axioms atEveryPrecision
end CoefficientPole.CertifiedPoleSides0010
