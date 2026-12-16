import UniformDerivativeContinuity0440
set_option autoImplicit false
namespace CoefficientPole.SelfODEStockStep0440
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open CutHost (Point less)
open RealGrid (guess)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative secant)
open BoundedSecantLipschitz0435 (TailBound)
open UniformDerivativeContinuity0440 (selfGraph boundTransfer)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open AnchoredMean (Up)
open AdjacentSplice (Same)
local notation "P" => RealLinear.product
local notation "R" => SignedQuotient.rate

private theorem tailProduct {A B : Family} {M N : Int} (MP : 0≤M) (NP : 0≤N)
    (A0 : TailBound M A) (B0 : TailBound N B) : TailBound (M*N) (P A B) := by
  obtain ⟨i,I⟩ := A0
  obtain ⟨j,J⟩ := B0
  refine ⟨max i j,fun w W => ?_⟩
  obtain ⟨x,y,X,Y,E⟩ := (RealLinear.center A B).unpack _ _ W
  have Q := bounded_mul MP NP (I x (lower_cutoff (Nat.le_max_left ..) X))
    (J y (lower_cutoff (Nat.le_max_right ..) Y))
  exact ⟨GaugeReplay.carryLe rfl E.symm Q.1,GaugeReplay.carryLe E.symm rfl Q.2⟩

private theorem tailPair {A B : Family} {M N : Int}
    (A0 : TailBound M A) (B0 : TailBound N B) : TailBound (M+N) (PiecewiseMesh.pair A B) := by
  obtain ⟨i,I⟩ := A0
  obtain ⟨j,J⟩ := B0
  refine ⟨max i j,?_⟩
  rintro _ ⟨d,D,x,y,X,Y,rfl⟩
  exact bounded_add (I x (lower_cutoff (Nat.le_trans (Nat.le_max_left ..) D) X))
    (J y (lower_cutoff (Nat.le_trans (Nat.le_max_right ..) D) Y))

private theorem recombine {A B : Family} (RA : Ready A) (RB : Ready B) :
    Agree (PiecewiseMesh.pair A (difference B A)) B := by
  apply CofinalSameAgreement0215.agree (PiecewiseMesh.close RA.2 (PrimitiveIncrement.below RB.2 RA.2)) RB.2
  intro n
  obtain ⟨x,X⟩ := RA.1 n
  obtain ⟨y,Y⟩ := RB.1 n
  refine ⟨_,y,PiecewiseMesh.assemble X (PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩),Y,?_⟩
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem zero : Ready (constant (atom 0)) := by
  exact ⟨fun n => ⟨_,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,by
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ E
    exact Int.lt_irrefl _ (RelationalTail.pos J E)⟩⟩

theorem propagate {X Y A B : Family} (RX : Ready X) (RY : Ready Y) (RA : Ready A) (RB : Ready B)
    (H : Up X Y ∨ Up Y X) {M : Int} (MP : 0≤M)
    (B0 : TailBound M A) (C0 : Close 1 X Y) (D0 : Close 1 A (R X A Y B)) :
    TailBound (2*M+3) B := by
  have D : TailBound (M+1) (R X A Y B) := boundTransfer RA B0 D0
  have E : TailBound 1 (difference Y X) := boundTransfer zero
    (show TailBound 0 (constant (atom 0)) from ⟨0,by rintro _ ⟨_,_,rfl⟩; exact ⟨by decide,by decide⟩⟩)
    (NamedContinuity.reverse (DerivativeContinuity0435.differenceClose.mp C0))
  have PT : TailBound (1*(M+1)) (P (difference Y X) (R X A Y B)) :=
    tailProduct (by decide) (by omega) E D
  rw [Int.one_mul] at PT
  have RS := ProductSecant0430.readyRate RX RA RY RB H
  have WS : Ready (difference Y X) :=
    ⟨PrimitiveIncrement.supply RY.1 RX.1,PrimitiveIncrement.below RY.2 RX.2⟩
  have PS : Ready (P (difference Y X) (R X A Y B)) := IntegratingFactor0435.productReady WS RS
  have DS : Ready (difference B A) :=
    ⟨PrimitiveIncrement.supply RB.1 RA.1,PrimitiveIncrement.below RB.2 RA.2⟩
  have I := DerivativeContinuity0435.increment RX RY RA RB H
  have TD := boundTransfer PS PT (NamedContinuity.close_of_agree ⟨I.2,I.1⟩ (by decide))
  have TT := tailPair B0 TD
  have TS : Ready (PiecewiseMesh.pair A (difference B A)) :=
    ⟨PiecewiseMesh.supply.mpr ⟨RA.1,DS.1⟩,PiecewiseMesh.close RA.2 DS.2⟩
  have T := boundTransfer TS TT (NamedContinuity.close_of_agree (recombine RA RB) (by decide))
  rw [show M+(M+1+1)+1=2*M+3 by omega] at T
  exact T

/-- A uniform local growth ledger for y'=y. Each sufficiently short ordered
    step propagates any previous eventual bound; the radius is selected
    before the point, its stock, and the step. -/
theorem ordered {F : Point → Point} {l u : Value}
    (D : UniformDerivative (selfGraph F) F l u) :
    ∃ r : Int, 0<r ∧ ∀ X Y, HeightWindow l u X → HeightWindow l u Y → less X Y →
      Close r (guess X) (guess Y) → ∀ M : Int, 0≤M →
        TailBound M (guess (F X)) → TailBound (2*M+3) (guess (F Y)) := by
  obtain ⟨m,MP,W⟩ := D 1 (by decide)
  refine ⟨max m 1,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun X Y HX HY XY N M MP0 E => ?_⟩
  have RX := RealGrid.ready X
  have derivative := W X X Y (F X) HX HX HY XY rfl
    (NamedContinuity.close_of_agree ⟨RX.2,RX.2⟩ MP)
    (NamedContinuity.clip MP (Int.le_max_left ..) N)
  exact propagate RX (RealGrid.ready Y) (RealGrid.ready (F X)) (RealGrid.ready (F Y))
    (.inl (WindowRate.wide XY)) MP0 E (NamedContinuity.clip (by decide) (Int.le_max_right ..) N) derivative

#print axioms propagate
#print axioms ordered
end CoefficientPole.SelfODEStockStep0440

