import RationalPoleLocalRate0000
import TwoSidedRationalPole0005
set_option autoImplicit false
namespace CoefficientPole.PoleRateSign0010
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

private theorem magNonneg (x : Int) : 0≤mag x := Int.ofNat_zero_le _
private theorem magNeg (x : Int) : mag (-x)=mag x := by simp [mag,Int.natAbs_neg]
private theorem magPos (x : Int) (H : 0≤x) : mag x=x := Int.natAbs_of_nonneg H

private theorem posCore (x y d : Int) (D : 0<d) (B : d≤y)
    (X : 2*mag (x-y)<d) : 0<x ∧ mag y≤2*mag x ∧ 2*mag x≤3*mag y := by
  let m := mag (x-y)
  have M : 0≤m := magNonneg _
  have MM : -m≤m := Int.le_trans (Int.neg_nonpos_of_nonneg M) M
  have Bounds : -m≤x-y ∧ x-y≤m := by
    rcases (Int.natAbs_eq (x-y) : x-y=m ∨ x-y= -m) with H|H
    · exact ⟨H ▸ MM,H ▸ Int.le_refl _⟩
    · exact ⟨H ▸ Int.le_refl _,H ▸ MM⟩
  have Y : 0<y := Int.lt_of_lt_of_le D B
  have Z : 2*m<y := Int.lt_of_lt_of_le X B
  have low : -y < 2*(x-y) := Int.lt_of_lt_of_le (Int.neg_lt_neg Z)
    (by rw [← Int.mul_neg]; exact Int.mul_le_mul_of_nonneg_left Bounds.1 (by decide))
  have high : 2*(x-y)<y := Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_left Bounds.2 (by decide)) Z
  have shift : 2*(x-y)+2*y=2*x := by rw [Int.mul_sub,Int.sub_add_cancel]
  have back : -y+2*y=y := by
    rw [show (2:Int)=1+1 by decide,Int.add_mul,Int.one_mul]
    have C : -y+y=0 := by rw [Int.add_comm,← Int.sub_eq_add_neg,Int.sub_self]
    rw [← Int.add_assoc,C,Int.zero_add]
  have front : y+2*y=3*y := by
    calc
      y+2*y = 1*y+2*y := by rw [Int.one_mul]
      _ = (1+2)*y := (Int.add_mul _ _ _).symm
      _ = 3*y := rfl
  have L := Int.add_lt_add_right low (2*y)
  have U := Int.add_lt_add_right high (2*y)
  rw [back,shift] at L
  rw [front,shift] at U
  have xp : 0<x := Int.lt_of_mul_lt_mul_left
    (by simpa using Int.lt_trans Y L : 2*0<2*x) (by decide)
  rw [magPos y (Int.le_of_lt Y), magPos x (Int.le_of_lt xp)]
  exact ⟨xp,Int.le_of_lt L,Int.le_of_lt U⟩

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
  have Pn : z.v*c.d<0 ↔ z.v<0 := by
    exact ⟨fun A => Int.lt_of_mul_lt_mul_right (by simpa using A : z.v*c.d<0*c.d) (Int.le_of_lt c.pos),
      fun A => by simpa using Int.mul_lt_mul_of_pos_right A c.pos⟩
  rcases Int.lt_or_gt_of_ne N with T|T
  · have T' : c.v≤ -1 := Int.le_of_lt_add_one (by simpa using T : c.v< -1+1)
    have B := Int.mul_le_mul_of_nonneg_right T' (Int.le_of_lt z.pos)
    rw [Int.neg_one_mul] at B
    have B' : z.d≤ -(c.v*z.d) := by simpa using Int.neg_le_neg B
    have X' : 2*mag (-(z.v*c.d) - -(c.v*z.d))<z.d := by
      rw [show -(z.v*c.d) - -(c.v*z.d) = -(z.v*c.d-c.v*z.d) by rw [Int.neg_sub,Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm,← Int.sub_eq_add_neg],magNeg,Int.sub_eq_add_neg]
      exact X
    obtain ⟨Q,M,W⟩ := posCore _ _ _ z.pos B' X'
    rw [magNeg,magNeg] at M W
    have H : z.v<0 := Pn.mp (by simpa using Int.neg_lt_neg Q)
    exact ⟨⟨fun F => False.elim (Int.lt_irrefl _ (Int.lt_trans H F)),fun F => False.elim (Int.lt_irrefl _ (Int.lt_trans T F))⟩,
      ⟨fun _ => T,fun _ => H⟩,M,W⟩
  · have T' : 1≤c.v := Int.add_one_le_iff.mpr T
    have B := Int.mul_le_mul_of_nonneg_right T' (Int.le_of_lt z.pos)
    rw [Int.one_mul] at B
    obtain ⟨Q,M,W⟩ := posCore _ _ _ z.pos B X
    have H := P.mp Q
    exact ⟨⟨fun _ => T,fun _ => H⟩,
      ⟨fun F => False.elim (Int.lt_irrefl _ (Int.lt_trans H F)),fun F => False.elim (Int.lt_irrefl _ (Int.lt_trans T F))⟩,M,W⟩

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
end CoefficientPole.PoleRateSign0010
