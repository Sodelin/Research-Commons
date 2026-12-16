import DerivativeContinuity0435
import CompletedSequenceGeometric0155
import LaurentRootGuardRecalibration0125
set_option autoImplicit false
namespace CoefficientPole.BoundedSecantLipschitz0435
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open FiniteIntervalBounds (Bounded)
open AnchoredMean (Up)
open AdjacentSplice (Same)
open ProductSecant0430 (divided)
open NamedGraph (Agree)
local notation "R" => SignedQuotient.rate

def TailBound (M : Int) (F : Family) := ∃ n : Nat, ∀ w, Late F n w → Bounded M w

private theorem coordinates {X Y : Family} (H : Up X Y ∨ Up Y X) :
    ∃ n : Nat, ∀ x y, Late X n x → Late Y n y → ¬Same x y := by
  rcases H with ⟨k,K,n,N⟩|⟨k,K,n,N⟩
  · exact ⟨n,fun x y X0 Y0 E => Int.ne_of_lt (RelationalTail.pos K (N x y X0 Y0)) E⟩
  · exact ⟨n,fun x y X0 Y0 E => Int.ne_of_lt (RelationalTail.pos K (N y x Y0 X0)) E.symm⟩

/-- A bound on the actual signed secants is enough: no derivative-limit,
    graph continuity or uniform denominator guard is required here. -/
theorem close {X Y A B : Family} (RX : Ready X) (RY : Ready Y) (RA : Ready A) (RB : Ready B)
    (H : Up X Y ∨ Up Y X) {M j : Int} (J : 0<j) (S : TailBound M (R X A Y B))
    (N : Close ((2*(2*j))*M) X Y) : Close j A B := by
  apply CompletedSequenceGeometric0155.closeOfCofinal RA.2 RB.2 J
  obtain ⟨u,U⟩ := coordinates H
  obtain ⟨v,V⟩ := S
  obtain ⟨w,W⟩ := N
  intro i
  let n := max (max u v) (max w i)
  have un : u≤n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have vn : v≤n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have wn : w≤n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have ini : i≤n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  obtain ⟨x,X0⟩ := RX.1 n
  obtain ⟨y,Y0⟩ := RY.1 n
  obtain ⟨a,A0⟩ := RA.1 n
  obtain ⟨b,B0⟩ := RB.1 n
  let z := divided x y a b
  have Q := U x y (lower_cutoff un X0) (lower_cutoff un Y0)
  have E := ProductSecant0430.area_exact x y a b Q
  have L : Late (R X A Y B) v z := SignedQuotient.late.mpr
    ⟨x,a,y,b,lower_cutoff vn X0,lower_cutoff vn A0,lower_cutoff vn Y0,lower_cutoff vn B0,Q,E⟩
  exact ⟨a,b,lower_cutoff ini A0,lower_cutoff ini B0,
    RateContinuity.pull (Int.mul_pos (by decide) (Int.mul_pos (by decide) J)) E (V z L)
      (W x y (lower_cutoff wn X0) (lower_cutoff wn Y0))⟩

/-- Equality of represented endpoint names does not itself constrain an
    arbitrary ordinate assignment. With one extensionality receipt it
    does: the nonapart case needs no secant and no excluded-middle split. -/
theorem nonapart {X Y A B : Family} (RX : Ready X) (RY : Ready Y)
    (E : ¬IsolatedPoleGuard0035.Apart X Y) (F : Agree X Y → Agree A B) :
    Agree A B :=
  F (LaurentRootGuardRecalibration0125.agreeOfNotApart RX.2 RY.2 E)

#print axioms close
#print axioms nonapart
end CoefficientPole.BoundedSecantLipschitz0435

