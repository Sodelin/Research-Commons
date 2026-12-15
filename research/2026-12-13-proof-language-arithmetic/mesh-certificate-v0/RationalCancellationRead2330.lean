import RationalReduction2325
import ReducedQuotientFTC2325
set_option autoImplicit false
namespace CoefficientPole.RationalCancellationRead2330
open ModulusZone (Value)
open AdjacentSplice (Same)
open RationalProgram (inv)
open RealLinear (mul)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RationalReduction2325 (residualNum residualDen)

theorem reciprocalProduct (x : Value) (H : x.v≠0) :
    x.v*(inv x).v = x.d*(inv x).d := by
  by_cases B : 0<x.v
  · simp only [inv,dif_pos B]
    exact Int.mul_comm _ _
  · have N : 0< -x.v := by omega
    simp only [inv,dif_neg B,dif_pos N,Int.mul_neg]
    rw [Int.mul_comm x.v x.d]

/-- Cross equality of two fractions gives equality of their actual evaluators
    on the shared nonzero domain. No cancellation at undefined points. -/
theorem quotientSame (u v c d : Value) (V : v.v≠0) (D : d.v≠0)
    (S : Same (RealLinear.mul u d) (RealLinear.mul v c)) :
    Same (RealLinear.mul u (inv v)) (RealLinear.mul c (inv d)) := by
  change (u.v*d.v)*(v.d*c.d)=(v.v*c.v)*(u.d*d.d) at S
  change (u.v*(inv v).v)*(c.d*(inv d).d)=(c.v*(inv d).v)*(u.d*(inv v).d)
  apply Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero V D)
  calc
    ((u.v*(inv v).v)*(c.d*(inv d).d))*(v.v*d.v) =
        ((u.v*d.v)*(c.d*(inv d).d))*(v.v*(inv v).v) := by ac_rfl
    _ = ((u.v*d.v)*(v.d*c.d))*((inv v).d*(inv d).d) := by
      rw [reciprocalProduct v V]; ac_rfl
    _ = ((v.v*c.v)*(u.d*d.d))*((inv v).d*(inv d).d) := by rw [S]
    _ = ((c.v*v.v)*(u.d*(inv v).d))*(d.v*(inv d).v) := by
      rw [reciprocalProduct d D]; ac_rfl
    _ = ((c.v*(inv d).v)*(u.d*(inv v).d))*(v.v*d.v) := by ac_rfl

theorem rawAgreement {p q : Row} (R : RationalReduction2325.Result p q)
    (x : Value) (H : (read q x).v≠0) :
    Same (RealLinear.mul (read p x) (inv (read q x)))
      (RealLinear.mul (read (residualNum R) x) (inv (read (residualDen R) x))) := by
  have E := (RationalReduction2325.exactRead R x).2
  have K : (read (residualDen R) x).v≠0 := by
    intro Z
    apply H
    exact (MasonSupportZero.zeroRecode E).mpr (by
      change (read R.common x).v * (read (residualDen R) x).v=0
      rw [Z,Int.mul_zero])
  exact quotientSame _ _ _ _ H K (RationalReduction2325.ratioCross R x)

theorem packetAgreement {p q : Row} (R : RationalReduction2325.Result p q)
    (x : Value) (H : (read q x).v≠0) :
    Same (QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) x)
      (QuotientPacket.val (MasonGuardPacket.coefficients (residualNum R))
        (MasonGuardPacket.coefficients (residualDen R)) x) := by
  exact AdjacentSplice.same_trans
    (CubicTiltFTC.prod (MasonGuardPacket.readPacket p x) (WindowPacket.inv_same (MasonGuardPacket.readPacket q x)))
    (AdjacentSplice.same_trans (rawAgreement R x H)
      (CubicTiltFTC.prod (MasonGuardPacket.readPacket (residualNum R) x)
        (WindowPacket.inv_same (MasonGuardPacket.readPacket (residualDen R) x))).symm)

theorem magnitudeTransport {x y : Value} {m : Int} (S : Same x y)
    (H : m*y.d < SquarefreeGuardTransfer.mag y.v) :
    m*x.d < SquarefreeGuardTransfer.mag x.v := by
  apply SignedOrderCore.ltUnscale y.pos
  have W := Int.mul_lt_mul_of_pos_left H x.pos
  have L : y.d*(m*x.d)=x.d*(m*y.d) := by ac_rfl
  rw [L,Int.mul_comm y.d,SquarefreeGuardTransfer.same_mag S,Int.mul_comm]
  simpa only [Int.mul_comm] using W

#print axioms magnitudeTransport
#print axioms quotientSame
#print axioms rawAgreement
#print axioms packetAgreement
end CoefficientPole.RationalCancellationRead2330
