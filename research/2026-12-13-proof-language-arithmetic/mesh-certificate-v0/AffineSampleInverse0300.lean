import CompletedAffineEvaluate0255
import CanonicalAffinePull
set_option autoImplicit false
namespace CoefficientPole.AffineSampleInverse0300
open ModulusZone (Value)
open RelationalTail (Family Sep)
open NamedGraph (constant)
open MetricChart (Close)
open MovingWindow (Near)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (graph)
open CanonicalAffinePull (preimage)
open EndpointMotion (add)

open SignedOrderCore PairArithmetic

private theorem sepPositive {r s x y : Value} (h : 0<s.v) {j : Int} (p : Sep j x y) :
    Sep (j*s.d) (affine r s x) (affine r s y) := by
  unfold affine
  rw [Spike.Stack.symV r (RealLinear.mul x s),Spike.Stack.symV r (RealLinear.mul y s)]
  apply (FamilyFTC.shiftSep _ _ _ _).mpr
  have w : 0<j*(y.v*x.d-x.v*y.d) := tri (mulPos x.pos y.pos) p
  have z := rightScale w (show (1:Int)≤s.v from h)
  rw [Int.one_mul] at z
  have q := scale (mulPos s.pos s.pos) (tri p z)
  dsimp only [RelationalTail.Sep,RealLinear.mul]
  simp only [timesSub,subTimes,timesComm,slide,switch] at q ⊢
  exact q

private theorem sepNegative {r s x y : Value} (h : s.v<0) {j : Int} (p : Sep j x y) :
    Sep (j*s.d) (affine r s y) (affine r s x) := by
  have hp : 0<(OrientedCut.neg s).v := by
    change 0< -s.v
    omega
  have t := sepPositive (r:=r) hp p
  have eq (z : Value) : RealLinear.mul z (OrientedCut.neg s)=OrientedCut.neg (RealLinear.mul z s) := by
    dsimp only [RealLinear.mul,OrientedCut.neg]
    congr 1
    exact timesNeg _ _
  unfold affine at t ⊢
  rw [Spike.Stack.symV r (RealLinear.mul x (OrientedCut.neg s)),Spike.Stack.symV r (RealLinear.mul y (OrientedCut.neg s)),
    eq,eq] at t
  have u := OrientedCut.reflected.mp ((FamilyFTC.shiftSep _ _ _ _).mp t)
  rw [Spike.Stack.symV r (RealLinear.mul y s),Spike.Stack.symV r (RealLinear.mul x s)]
  exact (FamilyFTC.shiftSep _ _ _ _).mpr u

theorem nearInverse (r s : Value) (S : s.v≠0) {x y : Value} {j : Int}
    (H : Near (j*s.d) (affine r s x) (affine r s y)) : Near j x y := by
  have D : s.v<0 ∨ 0<s.v := by omega
  rcases D with D|D
  · exact ⟨fun E => H.2 (sepNegative D E),fun E => H.1 (sepNegative D E)⟩
  · exact ⟨fun E => H.1 (sepPositive D E),fun E => H.2 (sepPositive D E)⟩

/-- Every already-selected image rational has a rational preimage;
    closeness implies source closeness without rebuilding the name. -/
theorem pullSampleAs (r s : Value) (S : s.v≠0) {X : Family} {x z : Value} {j : Int}
    (P : AdjacentSplice.Same (affine r s x) z)
    (H : Close (j*s.d) (graph r s X) (constant z)) :
    Close j X (constant x) := by
  obtain ⟨i,I⟩ := H
  refine ⟨i,?_⟩
  rintro u _ X0 ⟨_,_,rfl⟩
  have J := I (affine r s u) z (RepresentedAffinePoint.late.mpr ⟨u,X0,rfl⟩) ⟨i,Nat.le_refl _,rfl⟩
  exact nearInverse r s S ⟨fun E => J.1 (GaugeReplay.carrySep rfl P E),
    fun E => J.2 (GaugeReplay.carrySep P rfl E)⟩

theorem pullSample (r s : Value) (S : s.v≠0) {X : Family} {z : Value} {j : Int}
    (H : Close (j*s.d) (graph r s X) (constant z)) :
    Close j X (constant (preimage r s z)) :=
  pullSampleAs r s S (CanonicalAffinePull.onto r s z S) H

theorem mapUniform (r s : Value) {j : Int} (J : 0<j) :
    ∃ m : Nat, ∀ (X : Family) (x : Value), Close (Int.ofNat m+1) X (constant x) →
      Close j (graph r s X) (constant (affine r s x)) := by
  obtain ⟨n,N⟩ := RepresentedAffinePoint.modulus r s j J
  refine ⟨n,fun X x ⟨i,I⟩ => ⟨i,?_⟩⟩
  rintro _ _ U ⟨_,_,rfl⟩
  obtain ⟨u,U0,rfl⟩ := RepresentedAffinePoint.late.mp U
  exact N u x (I u x U0 ⟨i,Nat.le_refl _,rfl⟩)

#print axioms nearInverse
#print axioms pullSample
#print axioms mapUniform
end CoefficientPole.AffineSampleInverse0300
