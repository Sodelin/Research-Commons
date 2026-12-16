import CompoundingBinomial0410
import CofinalCompletedLimitUnique0120
set_option autoImplicit false
namespace CoefficientPole.EulerFactorialAgreement0410
open ModulusZone (Value)
open MovingWindow (atom Near)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (le)
open FactorialSeries0405 (partialSum name tends)
open CompoundingHeight0400 (compound)
open CompoundingAggregate0410 (upper)
open NamedGraph (constant Agree)
open RelationalTail (Sep Supply)
open MetricChart (Close)
open DeductiveEuler0340 (e)
open RealGrid (guess)
open CompletedConvergenceAlias0110 (Converges)
open SignedOrderCore (weak)

theorem finiteNear {j : Int} (J : 0<j) (m : Nat) (H : 3*j<Int.ofNat (m+2)) :
    Near j (partialSum (m+2)) (compound (m+1)) := by
  let x := partialSum (m+2)
  let y := compound (m+1)
  let n := Int.ofNat (m+2)
  let d := x.d*y.d
  let v := x.v*y.d-y.v*x.d
  have DP : 0<d := Int.mul_pos x.pos y.pos
  obtain ⟨L,R⟩ := CompoundingBinomial0410.finite m
  have V : 0≤v := by
    change 0*(x.d*y.d) ≤ (x.v*y.d+(-y.v)*x.d)*1 at L
    simpa only [Int.zero_mul,Int.mul_one,Int.neg_mul,←Int.sub_eq_add_neg] using L
  have T : n*v≤3*d := by
    change (x.v*y.d+(-y.v)*x.d)*n≤3*(x.d*y.d) at R
    simpa only [v,Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm _ n] using R
  constructor
  · intro S
    have P := RelationalTail.pos J S
    change x.v*y.d<y.v*x.d at P
    change 0≤x.v*y.d-y.v*x.d at V
    omega
  · intro S
    change y.d*x.d≤j*(x.v*y.d-y.v*x.d) at S
    rw [Int.mul_comm y.d x.d] at S
    have A := Int.mul_le_mul_of_nonneg_left S (weak (Int.lt_trans (Int.mul_pos (by decide) J) H))
    have B := Int.mul_le_mul_of_nonneg_left T (weak J)
    have C : n*d≤(3*j)*d := Int.le_trans A (by
      simpa only [v,d,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using B)
    exact Int.not_le.mpr (Int.mul_lt_mul_of_pos_right H DP) C

theorem prefixConverges : Converges (fun m => constant (partialSum m)) (guess e) := by
  apply (CofinalCompletedLimitUnique0120.shift 2).mp
  intro j J
  have B : 0<2*j := Int.mul_pos (by decide) J
  obtain ⟨d,D⟩ := CompoundingEuler0400.converges (2*j) B
  let q := (3*(2*j)).toNat
  refine ⟨max d q,fun m M => ?_⟩
  have H : 3*(2*j)<Int.ofNat (m+2) := by
    rw [Int.ofNat_eq_coe]
    have Q : q≤m := Nat.le_trans (Nat.le_max_right ..) M
    have U : (q : Int)≤m := Int.ofNat_le.mpr Q
    have P : (q : Int)=3*(2*j) := Int.toNat_of_nonneg (weak (Int.mul_pos (by decide) B))
    rw [P] at U
    omega
  have Q : d≤m+1 := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) M) (Nat.le_succ _)
  have E : 2+m=m+2 := Nat.add_comm _ _
  change Close j (constant (partialSum (2+m))) (guess e)
  rw [E]
  have C : Close (2*j) (constant (partialSum (m+2))) (constant (compound (m+1))) := by
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
    exact finiteNear B m H
  have S : Supply (constant (compound (m+1))) := fun i => ⟨_,i,Nat.le_refl _,rfl⟩
  exact NamedContinuity.join S C (D _ Q)

/-- The completed reciprocal-factorial series equals the actual
    reciprocal-integral construction of e. -/
theorem agrees : Agree name (guess e) :=
  CofinalCompletedLimitUnique0120.unique (P:=fun m => constant (partialSum m))
    (fun i => ⟨i,Nat.le_refl _,fun k => ⟨partialSum i,k,Nat.le_refl _,rfl⟩⟩)
    tends prefixConverges

#print axioms finiteNear
#print axioms agrees
end CoefficientPole.EulerFactorialAgreement0410

