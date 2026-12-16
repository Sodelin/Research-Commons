import CompletedReciprocalChart0330
import RationalCoordinateSubstitution0330
import OrderFreeFoldSeams0315
set_option autoImplicit false
namespace CoefficientPole.ReciprocalIntegralRoundTrip0330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le)
open RationalProgram (inv)
open DerivativeSeriesChart0155 (Chart)
open OrderFreeValueIntegral0255 (integral)
open NamedQuotient (name)
open AdjacentSplice (Same)
open RationalCoordinateSubstitution0330 (reciprocalSecant)
open ReciprocalOrder0330 (pointPositive invPositive order_iff involution)

abbrev twice (a b : Value) (X : Family) :=
  name (inv b) (inv a) inv (name a b inv X)

theorem twiceCenter {a b : Value} {X : Family}
    (A : 0<a.v) (O : le a b) (HX : Center a b X) : Center a b (twice a b X) := by
  have BP := pointPositive A O
  have R := CompletedReciprocalChart0330.center (invPositive BP) ((order_iff A BP).mpr O)
    (CompletedReciprocalChart0330.center A O HX)
  rw [involution A,involution BP] at R
  exact R

theorem jacobian (x : Value) (X : 0<x.v) :
    Same (RealLinear.mul (reciprocalSecant x x) (reciprocalSecant (inv x) (inv x))) (MovingWindow.atom 1) := by
  have Y : 0<(inv x).v := invPositive X
  have P : 0<(RealLinear.mul x x).v := Int.mul_pos X X
  have Q : 0<(RealLinear.mul (inv x) (inv x)).v := Int.mul_pos Y Y
  unfold reciprocalSecant
  rw [ReciprocalOrder0330.invPos P,ReciprocalOrder0330.invPos Q]
  simp [Same,RealLinear.mul,OrientedCut.neg,MovingWindow.atom,Int.neg_mul_neg,ReciprocalOrder0330.invPos X,Int.mul_comm]

/-- Independent completed readouts after two reciprocal chart changes
    agree with the original center and endpoints. Integral agreement
    requires no choice of endpoint order. -/
theorem integralTwice (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {h P N : Int}
    (A : 0<a.v) (O : le a b) (C : Chart p q l k a b X h P N)
    (HU : Center a b U) (HV : Center a b V) :
    Agree (integral p q l k a b (twice a b X) (twice a b U) (twice a b V))
      (integral p q l k a b X U V) :=
  OrderFreeFoldSeams0315.recode p q l k O ⟨twiceCenter A O C.1,C.2⟩ C
    (twiceCenter A O HU) HU (twiceCenter A O HV) HV
    (CompletedReciprocalChart0330.twice A O C.1)
    (CompletedReciprocalChart0330.twice A O HU) (CompletedReciprocalChart0330.twice A O HV)

#print axioms twiceCenter
#print axioms jacobian
#print axioms integralTwice
end CoefficientPole.ReciprocalIntegralRoundTrip0330
