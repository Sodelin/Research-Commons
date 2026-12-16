import CompletedDeductiveExp0400
import CompletedHornerArithmetic0055
set_option autoImplicit false
namespace CoefficientPole.ProductPoint0405
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open MovingWindow (atom)
open WindowSlope (le)
open RelationalTail (Family Late Lower Supply Cauchy Sep lower_cutoff)
open NamedGraph (Agree)
open RealLinear (mul product)
open SignedOrderCore (weak mulPos)
open AdjacentSplice (Same)

abbrev samples (X Y : Point) : Family := product (RealGrid.guess X) (RealGrid.guess Y)

theorem ready (X Y : Point) : Supply (samples X Y) ∧ Cauchy (samples X Y) := by
  have RX := RealGrid.ready X
  have RY := RealGrid.ready Y
  exact ⟨RealLinear.supply (RealLinear.center _ _) RX.1 RY.1,
    CompletedHornerArithmetic0055.productCauchy RX.1 RY.1 RX.2 RY.2⟩

def point (X Y : Point) : Point :=
  CutHost.value (CutShape.cut (ready X Y).1 (ready X Y).2)

theorem nameAgree (X Y : Point) : Agree (samples X Y) (RealGrid.guess (point X Y)) := by
  have R := ready X Y
  have Q := RealGrid.ready (point X Y)
  exact (RelationalTail.same_iff R.1 Q.1 R.2 Q.2).mpr
    (fun p => ((RealGrid.tests (point X Y) p).1).symm)

theorem fromCoordinates {X Y : Point} {n : Nat} {x y : Value}
    (XX : Late (RealGrid.guess X) n x) (YY : Late (RealGrid.guess Y) n y) :
    Late (samples X Y) n (RealLinear.mul x y) :=
  (RealLinear.center _ _).pack n x y XX YY

/-- Each multiplier keeps its own rational approximation. Their product
    is near all sufficiently fine coordinates of the completed product. -/
theorem readNear (X Y : Point) (j : Int) (J : 0<j) :
    ∃ n, ∀ x y z, Late (RealGrid.guess X) n x → Late (RealGrid.guess Y) n y →
      Late (RealGrid.guess (point X Y)) n z → MovingWindow.Near j (RealLinear.mul x y) z := by
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (nameAgree X Y) J
  exact ⟨n,fun _ _ _ XX YY Z => N _ _ (fromCoordinates XX YY) Z⟩

private theorem monoMul {a b x y : Value} (A : 0<a.v) (B : 0<b.v)
    (AX : le a x) (BY : le b y) : le (RealLinear.mul a b) (RealLinear.mul x y) := by
  have X := ReciprocalOrder0330.pointPositive A AX
  have D := Int.mul_le_mul_of_nonneg_left BY (Int.le_of_lt (Int.mul_pos X a.pos))
  change (a.v*b.v)*(x.d*y.d) ≤ (x.v*y.v)*(a.d*b.d)
  have C' : (a.v*b.v)*(x.d*y.d) ≤ (x.v*b.v)*(a.d*y.d) := by
    have C0 := Int.mul_le_mul_of_nonneg_right AX (Int.le_of_lt (Int.mul_pos B y.pos))
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using C0
  have D' : (x.v*b.v)*(a.d*y.d) ≤ (x.v*y.v)*(a.d*b.d) := by
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using D
  exact Int.le_trans C' D'

theorem positive {X Y : Point} (PX : less (rat (atom 0)) X) (PY : less (rat (atom 0)) Y) :
    less (rat (atom 0)) (point X Y) := by
  obtain ⟨a,A,L⟩ := PX
  obtain ⟨b,B,R⟩ := PY
  have AP : 0<a.v := by
    change 0*a.d < a.v*1 at A
    simpa only [Int.zero_mul,Int.mul_one] using A
  have BP : 0<b.v := by
    change 0*b.d < b.v*1 at B
    simpa only [Int.zero_mul,Int.mul_one] using B
  obtain ⟨m,M⟩ := RealGrid.left L
  obtain ⟨n,N⟩ := RealGrid.left R
  apply CutHost.left.mpr
  change Lower (samples X Y) (atom 0)
  let ab := RealLinear.mul a b
  have AB : 0<ab.v := Int.mul_pos AP BP
  refine ⟨ab.d,ab.pos,max m n,fun z Z => ?_⟩
  obtain ⟨x,y,X0,Y0,E⟩ := (RealLinear.center _ _).unpack (max m n) z Z
  have AX := weak (M x (lower_cutoff (Nat.le_max_left _ _) X0))
  have BY := weak (N y (lower_cutoff (Nat.le_max_right _ _) Y0))
  have H : le ab z := GaugeReplay.carryLe rfl E.symm (monoMul AP BP AX BY)
  simpa [RelationalTail.Sep,atom] using ReciprocalOrder0330.guardPositive AB H

#print axioms ready
#print axioms point
#print axioms readNear
#print axioms positive
end CoefficientPole.ProductPoint0405
