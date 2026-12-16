import NormalizedExponentialIVP0435
set_option autoImplicit false
namespace CoefficientPole.IntegratingFactorCancellation0435
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom)
open RelationalTail (Family Late)
open OrientedCut (reverse neg)
open NamedGraph (Agree constant)
open PiecewiseMesh (pair assemble)
open RealLinear (product mul)
open RealGrid (guess)
open RateGate (Ready)
open EndpointMotion (add)

private theorem zeroReady : Ready (constant (atom 0)) := by
  refine ⟨fun n => ⟨atom 0,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,?_⟩⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ H
  exact Int.lt_irrefl _ (RelationalTail.pos J H)

theorem cancels {A B : Family} (RA : Ready A) (RB : Ready B) :
    Agree (pair (product A B) (product (reverse A) B)) (constant (atom 0)) := by
  have AR : Ready (reverse A) := ⟨OrientedCut.supply RA.1,OrientedCut.cauchy RA.2⟩
  have L := IntegratingFactor0435.productReady RA RB
  have R := IntegratingFactor0435.productReady AR RB
  apply CofinalSameAgreement0215.agree (PiecewiseMesh.close L.2 R.2) zeroReady.2
  intro n
  obtain ⟨a,A0⟩ := RA.1 n
  obtain ⟨b,B0⟩ := RB.1 n
  have P := (RealLinear.center A B).pack n a b A0 B0
  have Q := (RealLinear.center (reverse A) B).pack n (neg a) b
    (OrientedCut.late.mpr ⟨a,A0,rfl⟩) B0
  refine ⟨_,atom 0,assemble P Q,⟨n,Nat.le_refl _,rfl⟩,?_⟩
  simp only [AdjacentSplice.Same,add,AdjacentSplice.plus,RealLinear.mul,OrientedCut.neg,atom,Int.mul_one,Int.zero_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

/-- Actual completed derivative target of f*exp(-t) cancels exactly
    when the two derivative values are f and -exp(-t). -/
theorem completed (A B : Point) :
    Agree (pair (product (guess A) (guess B))
      (product (guess (ExpReflectedDerivative0435.reflect A)) (guess B))) (guess (rat (atom 0))) := by
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have RR := RealGrid.ready (ExpReflectedDerivative0435.reflect A)
  have H := ExpReflectedDerivative0435.reflectName A
  have P := IntegratingFactor0435.productCongr RR RB
      ⟨OrientedCut.supply RA.1,OrientedCut.cauchy RA.2⟩ RB ⟨H.2,H.1⟩ ⟨RB.2,RB.2⟩
  have L := IntegratingFactor0435.productReady RA RB
  have S := IntegratingFactor0435.productReady
    ⟨OrientedCut.supply RA.1,OrientedCut.cauchy RA.2⟩ RB
  have E := NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨L.1,S.1⟩)
    (DirectedWindowCalculus.pair_agree ⟨L.2,L.2⟩ P) (cancels RA RB)
  have Z := NamedGraph.trans (CutHost.name_exact (rat (atom 0))).1
    (ExponentialNegation0410.constRat (atom 0))
    (CompletedExpContinuity0415.nameGuess (rat (atom 0)))
  exact NamedGraph.trans zeroReady.1 E Z

#print axioms cancels
#print axioms completed
end CoefficientPole.IntegratingFactorCancellation0435
