import RationalPoleLocalRate0000
import TwoSidedRationalPole0005
set_option autoImplicit false
namespace CoefficientPole.PoleRateSign0005
open ModulusZone (Value)
open SquarefreeGuardTransfer (mag)
open EndpointMotion (add)
open OrientedCut (neg)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RationalShiftFactor0000 (shifted order quotient power)
open MovingWindow (atom)
open WindowOscillation (InWindow)

def Compare (z c : Value) : Prop :=
  (0 < z.v ↔ 0 < c.v) ∧ (z.v < 0 ↔ c.v < 0) ∧
  mag c.v*z.d ≤ 2*(mag z.v*c.d) ∧ 2*(mag z.v*c.d) ≤ 3*(mag c.v*z.d)

private theorem magProd (a b : Int) (H : 0<b) : mag (a*b)=mag a*b := by
  unfold mag
  rw [Int.natAbs_mul]
  exact (Int.ofNat_mul _ _).trans (congrArg (Int.ofNat a.natAbs * ·) (Int.natAbs_of_nonneg (Int.le_of_lt H)))

theorem small (z c h : Value) (L : Int) (N : c.v≠0)
    (E : mag (add z (neg c)).v*h.d ≤ L*mag h.v*(add z (neg c)).d)
    (S : 2*(L*mag h.v*c.d)<h.d) : Compare z c := by
  change mag (z.v*c.d + -c.v*z.d)*h.d ≤ L*mag h.v*(z.d*c.d) at E
  rw [Int.neg_mul] at E
  have X : 2*mag (z.v*c.d + -(c.v*z.d)) < z.d := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt h.pos)
    rw [Int.mul_assoc]
    apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left E (by decide : (0:Int)≤2))
    rw [show 2*(L*mag h.v*(z.d*c.d))=z.d*(2*(L*mag h.v*c.d)) by ac_rfl]
    exact Int.mul_lt_mul_of_pos_left S z.pos
  unfold Compare
  rw [← magProd c.v z.d z.pos,← magProd z.v c.d c.pos]
  have P : 0<z.v*c.d ↔ 0<z.v := by
    exact ⟨fun A => Int.lt_of_mul_lt_mul_right (by simpa using A : 0*c.d < z.v*c.d) (Int.le_of_lt c.pos),fun A => Int.mul_pos A c.pos⟩
  have Z : z.v*c.d=0 ↔ z.v=0 := by simp [Int.mul_eq_zero,Int.ne_of_gt c.pos]
  have D := z.pos
  have U (x : Int) : x=mag x ∨ x= -mag x := Int.natAbs_eq x
  have R := U (z.v*c.d + -(c.v*z.d))
  have Y := U (z.v*c.d)
  have J := U (c.v*z.d)
  have M (x : Int) : 0≤mag x := Int.ofNat_zero_le _
  have F := M (z.v*c.d + -(c.v*z.d))
  have G := M (z.v*c.d)
  have I := M (c.v*z.d)
  rcases Int.lt_or_gt_of_ne N with T|T
  · have B := Int.mul_le_mul_of_nonneg_right (show c.v≤ -1 by omega) (Int.le_of_lt D)
    rw [Int.neg_one_mul] at B
    omega
  · have B := Int.mul_le_mul_of_nonneg_right (show 1≤c.v by omega) (Int.le_of_lt D)
    rw [Int.one_mul] at B
    omega

theorem twoSidedCompare (p q : Row) (r : Value) (n : Nat) (N : order q r=some n)
    (P : (read p r).v ≠ 0) :
    ∃ a b L, CutAudit.lt a (atom 0) ∧ CutAudit.lt (atom 0) b ∧ 0<L ∧
      ∀ h, InWindow h a b → h.v≠0 →
      let c := QuotientPacket.val (shifted p r) (quotient q r n) (atom 0)
      2*(L*mag h.v*c.d)<h.d →
      Compare (RealLinear.mul (power h n) (RealLinear.mul (read p (add r h))
        (RationalProgram.inv (read q (add r h))))) c := by
  obtain ⟨a,b,L,A,B,K,E⟩ := TwoSidedRationalPole0005.twoSidedError p q r n N
  exact ⟨a,b,L,A,B,K,fun h H V => small _ _ h L
    (RationalPoleLocalRate0000.leadingNonzero p q r n N P) (E h H V)⟩

#print axioms small
#print axioms twoSidedCompare
end CoefficientPole.PoleRateSign0005
