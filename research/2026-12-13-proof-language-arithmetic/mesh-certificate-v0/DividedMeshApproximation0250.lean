import JointNormalizedMeans0250
import CompletedQuotientMesh0245
set_option autoImplicit false
namespace CoefficientPole.DividedMeshApproximation0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late Sep Upper Lower lower_cutoff)
open MovingWindow (atom)
open NamedGraph (constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowSlope (le)
open NamedJointQuotient (pin)
open DerivativeSeriesChart0155 (Chart)
open PrimitiveRate (formed)
open AnchoredMean (Up)
open AdjacentSplice (Same)
open JointNormalizedMeans0250 (divided)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalMeshMean0235 (mean)
open RationalProgram (Away inv)
open SymbolicResidual0015 (disp)
open SignedOrderCore (positive mulPos)
open CompletedQuotientMesh0245 (increment actual)

def Width (U V : Family) (k : Int) : Prop :=
  ∃ i : Nat, ∀ u v, Late U i u → Late V i v → Sep k u v

private theorem box {u v : Value} {k : Int} (D : Sep k u v) : Away k (disp u v) := by
  apply Or.inl
  change u.d*v.d ≤ k*(v.v*u.d-u.v*v.d) at D
  change v.d*u.d ≤ k*(v.v*u.d+(-u.v)*v.d)
  rwa [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d]

private theorem scale {u v w : Value} (H : CutAudit.lt u v) :
    Same (WindowSlope.area u v (mean u v w)) (add w (neg (atom 0))) := by
  have E : Same (WindowSlope.area u v (mean u v w)) w := by
    rw [TernarySecantControl0215.areaEq]
    exact AdjacentSplice.same_trans (by simp [Same,mean,RealLinear.mul,Int.mul_assoc])
      (CancelledHoleAudit2325.cancel_mul_inv (disp u v) w
        (Int.ne_of_gt (RationalMeshMean0235.positiveGap H)))
  exact AdjacentSplice.same_trans E (by simp [Same,add,AdjacentSplice.plus,neg,atom])

/-- A shared lower-width bound controls the division. Approximation order
    need not encode separate numerator or denominator sample choices. -/
theorem transfer {U V F G : Family} {j k : Int} (J : 0<j) (K : 0<k) (W : Width U V k)
    (SU : Supply U) (SV : Supply V) (CU : Cauchy U) (CV : Cauchy V)
    (SF : Supply F) (SG : Supply G) (CF : Cauchy F) (CG : Cauchy G)
    (H : Close ((2*(2*j))*k) F G) :
    Close j (divided U V F) (divided U V G) := by
  have P : Up U V := ⟨k,K,W⟩
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have A := PrimitiveCut.cauchy Z.1 SF CU CV Z.2.1 CF P
  have B := PrimitiveCut.cauchy Z.1 SG CU CV Z.2.1 CG P
  apply CompletedSequenceGeometric0155.closeOfCofinal A B J
  intro i
  obtain ⟨r,R⟩ := W
  obtain ⟨s,S⟩ := H
  let n := max i (max r s)
  have IN : i≤n := Nat.le_max_left ..
  have RN : r≤n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have SN : s≤n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  obtain ⟨u,U0⟩ := SU n
  obtain ⟨v,V0⟩ := SV n
  obtain ⟨f,F0⟩ := SF n
  obtain ⟨g,G0⟩ := SG n
  have UV := R u v (lower_cutoff RN U0) (lower_cutoff RN V0)
  have Q := RelationalTail.pos K UV
  have D := RateContinuity.pull (mulPos (positive 1) (mulPos (positive 1) J))
    (RealLinear.slope f g (inv (disp u v))) (RationalProgram.inv_box K (box UV))
    (S f g (lower_cutoff SN F0) (lower_cutoff SN G0))
  have E : Late (constant (atom 0)) i (atom 0) := ⟨i,Nat.le_refl _,rfl⟩
  exact ⟨mean u v f,mean u v g,PrimitiveRate.late.mpr
    ⟨u,_,v,f,lower_cutoff IN U0,E,lower_cutoff IN V0,lower_cutoff IN F0,Q,scale Q⟩,
    PrimitiveRate.late.mpr ⟨u,_,v,g,lower_cutoff IN U0,E,lower_cutoff IN V0,lower_cutoff IN G0,Q,scale Q⟩,D⟩

private theorem finiteReady (p q : Row) (l k m : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V) :
    RateGate.Ready (increment p q l k m a b X U V) := by
  have Q := CompletedTaylorCleared0055.evalControl (IntegratedTaylorJet0245.rowControl p q l k m C)
    CompletedTaylorCleared0055.dispControl
  obtain ⟨SU,CU⟩ := NamedBivariatePolynomial0030.completion Q O C.1 HU
  obtain ⟨SV,CV⟩ := NamedBivariatePolynomial0030.completion Q O C.1 HV
  exact ⟨PrimitiveIncrement.supply SV SU,PrimitiveIncrement.below CV CU⟩

theorem uniform (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) {j r : Int} (J : 0<j) (R : 0<r) :
    ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center a b U → Center a b V →
      (∃ u, Upper U u ∧ Lower V u) → Width U V r →
      Close j (divided U V (increment p q l k m a b X U V)) (divided U V (actual p q l k a b X U V)) := by
  have T := mulPos (mulPos (positive 1) (mulPos (positive 1) J)) R
  obtain ⟨d,D⟩ := CompletedQuotientMesh0245.uniform p q l k O C T
  refine ⟨d,fun m M U V HU HV S W => ?_⟩
  obtain ⟨A,AC,_⟩ := CompletedQuotientMesh0245.complete p q l k O C HU HV S
  obtain ⟨F,FC⟩ := finiteReady p q l k m O C HU HV
  exact transfer J R W HU.1 HV.1 HU.2.1 HV.2.1 F A FC AC (D m M U V HU HV S)

#print axioms transfer
#print axioms uniform
end CoefficientPole.DividedMeshApproximation0250

