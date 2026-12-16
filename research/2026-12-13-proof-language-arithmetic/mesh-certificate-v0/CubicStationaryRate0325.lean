import ControlledMapOrder0305
import FiniteHornerSecant
set_option autoImplicit false
namespace CoefficientPole.CubicStationaryRate0325
open ModulusZone (Value)
open RelationalTail (Sep)
open CutAudit (lt)
open WindowSlope (le)
open WindowOscillation (InWindow)
open AdjacentSplice (Same)
open MovingWindow (atom)
open FiniteHornerModulus (eval)
open SignedOrderCore (mulPos)
local notation "M" => RealLinear.mul

def cube (x : Value) := M (M x x) x
def coeffs : List Value := [atom 0,atom 0,atom 0,atom 1]

theorem coeffsSame (x : Value) : Same (eval x coeffs) (cube x) := by
  simp [coeffs,Same,eval,cube,atom,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem squareNonnegative (u : Int) : 0≤u*u := by
  by_cases H : 0≤u
  · exact Int.mul_nonneg H H
  · have K : 0≤ -u := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg K K

private theorem cubeGap (p q : Int) (H : p≤q) :
    (q-p)*(q-p)*(q-p) ≤ 4*(q*q*q-p*p*p) := by
  let N := q-p
  let B := q*q+q*p+p*p
  have N0 : 0≤N := Int.sub_nonneg_of_le H
  have A := squareNonnegative (q+p)
  have Eq : 4*B - N*N=3*((q+p)*(q+p)) := by
    simp only [B,N,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    rw [show q*(q*3)=3*(q*q) by ac_rfl,show p*(q*3)=3*(p*q) by ac_rfl,
      show p*(p*3)=3*(p*p) by ac_rfl,show q*(q*4)=4*(q*q) by ac_rfl,
      show p*(q*4)=4*(p*q) by ac_rfl,show p*(p*4)=4*(p*p) by ac_rfl]
    omega
  have L : N*N ≤ 4*B := by
    have U := Int.mul_nonneg (show (0:Int)≤3 by decide) A
    omega
  have R := Int.mul_le_mul_of_nonneg_right L N0
  have D : B*N=q*q*q-p*p*p := by
    simp only [B,N,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    omega
  rw [Int.mul_assoc 4 B N,D] at R
  exact R

theorem inverseCubic {x y : Value} {j : Int} (J : 0<j) (S : Sep j x y) :
    Sep (4*(j*j*j)) (cube x) (cube y) := by
  let D := x.d*y.d
  let P := x.v*y.d
  let Q := y.v*x.d
  let N := Q-P
  have DP : 0<D := mulPos x.pos y.pos
  have B : D≤j*N := S
  have C := Int.le_trans (Int.le_of_lt DP) B
  have BP := Int.le_of_lt DP
  have B2 : D*D≤(j*N)*(j*N) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right B BP) (Int.mul_le_mul_of_nonneg_left B C)
  have B3 : D*D*D≤(j*N)*(j*N)*(j*N) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right B2 BP)
      (Int.mul_le_mul_of_nonneg_left B (Int.mul_nonneg C C))
  have L : P≤Q := Int.le_of_lt (RelationalTail.pos J S)
  have K := Int.mul_le_mul_of_nonneg_left (cubeGap P Q L) (Int.le_of_lt (mulPos (mulPos J J) J))
  have Q0 : D*D*D≤(4*(j*j*j))*(Q*Q*Q-P*P*P) := by
    apply Int.le_trans B3
    simpa only [N,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using K
  simpa only [RelationalTail.Sep,cube,RealLinear.mul,D,P,Q,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using Q0

/-- The map x^3 may be substituted across its stationary point.
    Unlike a positive lower derivative bound, this separation proof
    does not discard the interval around zero. -/
theorem rate (a b : Value) : ControlledMapOrder0305.Rate (fun x => eval x coeffs) a b := by
  intro j J
  have P := mulPos (show (0:Int)<4 by decide) (mulPos (mulPos J J) J)
  exact ⟨_,P,fun x y _ _ S => GaugeReplay.carrySep (coeffsSame x).symm (coeffsSame y).symm (inverseCubic J S)⟩

#print axioms inverseCubic
#print axioms rate
end CoefficientPole.CubicStationaryRate0325
