import CompoundingHeight0400
import EulerNarrowBracket0345
import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.CompoundingEuler0400
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open LogPositivity0335 (interval)
open RelationalTail (Supply Lower Upper)
open MetricChart (Close)
open NamedGraph (constant)
open WindowSlope (le)
open DeductiveEuler0340 (e)
open RealGrid (guess)
open CompoundingHeight0400 (compound)
open SignedOrderCore (weak)
open CompletedConvergenceAlias0110 (Converges)

private theorem sep {x y : Value} (H : lt x y) :
    RelationalTail.Sep (x.d*y.d) x y := by
  have P : 1≤y.v*x.d-x.v*y.d := (SignedOrderCore.gap _ _).mp H
  simpa only [Int.mul_one] using
    Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (Int.mul_pos x.pos y.pos))

private theorem constantLower {x y : Value} (H : lt x y) : Lower (constant y) x := by
  refine ⟨_,Int.mul_pos x.pos y.pos,0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact sep H

private theorem constantUpper {x y : Value} (H : lt x y) : Upper (constant x) y := by
  refine ⟨_,Int.mul_pos x.pos y.pos,0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact sep H

private theorem eventuallyBracket {p q : Value} (P : lt (atom 1) p) (Q : lt (atom 1) q)
    (L : Upper (interval (atom 1) p) (atom 1)) (U : Lower (interval (atom 1) q) (atom 1)) :
    ∃ d : Nat, ∀ m, d≤m → le p (compound m) ∧ le (compound m) q := by
  have A : 0<(atom 1).v := by decide
  obtain ⟨PS,PC⟩ := ReciprocalIntegrable0335.ready A P
  obtain ⟨QS,QC⟩ := ReciprocalIntegrable0335.ready A Q
  obtain ⟨x,HX,XL⟩ := (MetricChart.core PS PC).right _ L
  obtain ⟨y,HY,YU⟩ := (MetricChart.core QS QC).left _ U
  have S : Supply (constant (atom 1)) := fun i => ⟨atom 1,i,Nat.le_refl _,rfl⟩
  obtain ⟨j,J,T⟩ := MetricChart.slack S (constantLower HX) (constantUpper HY)
  refine ⟨(2*j).toNat,?_⟩
  intro m M
  have C : 2*j≤Int.ofNat (m+1) := by
    have E : Int.ofNat (m+1)=Int.ofNat m+1 := rfl
    rw [E,Int.ofNat_eq_coe]
    have K : 0≤2*j := Int.le_of_lt (Int.mul_pos (by decide) J)
    have F : ((2*j).toNat : Int) ≤ m := Int.ofNat_le.mpr M
    rw [Int.toNat_of_nonneg K] at F
    omega
  have Z := T _ (NamedContinuity.reverse (CompoundingHeight0400.close J m C))
  have R : lt (atom 1) (compound m) :=
    CompoundingPowers0400.aboveOne (CompoundingRectangle0400.stepHigh _ (SignedOrderCore.positive m)) m
  have RS := (ReciprocalIntegrable0335.ready A R).1
  constructor
  · apply Int.le_of_not_gt
    intro B
    exact RelationalTail.disjoint RS Z.1 (LogOrder0340.propagateUpper R B XL)
  · apply Int.le_of_not_gt
    intro B
    exact RelationalTail.disjoint RS (LogOrder0340.propagateLower Q B YU) Z.2

/-- The finite-compound rationals converge to the constructed reciprocal-area
    inverse e, not merely a family with logarithms approaching one. -/
theorem converges : Converges (fun m => constant (compound m)) (guess e) := by
  intro j J
  obtain ⟨p,q,HP,_,PE,EQ,_,_,PQ,NearPQ,L,U⟩ := EulerNarrowBracket0345.logged J
  have HQ := TubePatch.smaller HP (weak PQ)
  obtain ⟨d,D⟩ := eventuallyBracket HP HQ L U
  refine ⟨d,fun m M => ?_⟩
  obtain ⟨A,B⟩ := D m M
  exact NamedContinuity.reverse (MetricChart.width J ((RealGrid.tests e p).1.mpr PE)
    ((RealGrid.tests e q).2.mpr EQ) NearPQ.1 A B)

#print axioms converges
end CoefficientPole.CompoundingEuler0400

