import AnchoredStableBracket0500
import UniformDerivativeContinuity0440
set_option autoImplicit false
namespace CoefficientPole.AnchoredFlatConstructive0500
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open RealGrid (guess score Tagged)
open MetricChart (Close)
open RelationalTail (Family Late mid)
open NamedGraph (Agree constant)
open RateGate (Ready)
open WeightedReal0420 (Cell)
open PiecewiseMesh (pair)
open MovingWindow (atom)
open RealMeshReverse0420 (increment)
open GenericUniformFTC0430 (secant)
open ExpUniform0420 (HeightWindow)

open AnchoredFlat0450 (z Z Certified AnchoredZero)

private theorem zReady : Ready Z := AnchoredRateCongruence0410.zeroReady

private theorem zPair : Agree (pair Z Z) Z := by
  apply CofinalSameAgreement0215.agree (PiecewiseMesh.close zReady.2 zReady.2) zReady.2
  intro n
  have H : Late Z n (atom 0) := ⟨n,Nat.le_refl _,rfl⟩
  exact ⟨_,atom 0,PiecewiseMesh.assemble H H,H,rfl⟩

private theorem join {P : Point → Point} {A B C : Point} {e : Int} (E : 0<e)
    (AB : less A B) (BC : less B C) (L : Certified P E A B) (R : Certified P E B C) :
    Certified P E A C := by
  obtain ⟨H,S,HR,SR,HI,SZ,H0⟩ := L
  obtain ⟨J,U,JR,UR,JI,UZ,J0⟩ := R
  have a := RealGrid.ready (P A)
  have b := RealGrid.ready (P B)
  have c := RealGrid.ready (P C)
  exact ⟨pair H J,pair S U,⟨PiecewiseMesh.supply.mpr ⟨HR.1,JR.1⟩,PiecewiseMesh.close HR.2 JR.2⟩,
    ⟨PiecewiseMesh.supply.mpr ⟨SR.1,UR.1⟩,PiecewiseMesh.close SR.2 UR.2⟩,
    NamedGraph.trans (PiecewiseMesh.supply.mpr
      ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.supply c.1 b.1⟩)
      (DirectedWindowCalculus.pair_agree HI JI) (DirectedWindowCalculus.cocycle_names a b c),
    NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨zReady.1,zReady.1⟩)
      (DirectedWindowCalculus.pair_agree SZ UZ) zPair,
    WeightedReal0420.join E (RealGrid.supply B)
      (WeightedReal0420.ordered (WindowRate.wide AB))
      (WeightedReal0420.ordered (WindowRate.wide BC)) H0 J0⟩

theorem divide {P : Point → Point} {a b : Value} (AB : le a b)
    (bar : GaugeBar.Bar a b) (D : AnchoredZero P a b) {e : Int} (E : 0<e) :
    CompletedGauge.Division (fun x y => lt x y → ¬¬Certified P E (rat x) (rat y)) a b := by
  apply CompletedGauge.cousin AB (by decide : (0:Int)<1) bar
  intro L U C lo hi
  obtain ⟨p0,P0⟩ := (rat a).left
  obtain ⟨q0,Q0⟩ := (rat b).right
  let T : Point := ⟨L,U,C,⟨p0,lo p0 P0⟩,⟨q0,hi q0 Q0⟩⟩
  have HT : HeightWindow a b T := by
    constructor
    · intro H
      obtain ⟨p,A,P⟩ := C.right a (CutHost.right.mp H)
      exact C.apart p (lo p A) P
    · intro H
      obtain ⟨q,B,Q⟩ := C.left b (CutHost.left.mp H)
      exact C.apart q Q (hi q B)
  have chartRat {x : Value} (AX : le a x) (XB : le x b) : HeightWindow a b (rat x) :=
    ⟨fun H => Int.not_lt.mpr AX (CutHost.embed.mp H),fun H => Int.not_lt.mpr XB (CutHost.embed.mp H)⟩
  obtain ⟨m,M,H⟩ := D T HT e E
  obtain ⟨p,q,PL,QU,N⟩ := CutMesh.narrow C (lo p0 P0) (hi q0 Q0) M
  refine ⟨p,q,PL,QU,fun x y AX XY YB PX YQ NX NY _ strict => ?_⟩
  intro bad
  have TX : Close m (guess T) (guess (rat x)) :=
    RealFineClose0420.common M PL QU PX (TubePatch.larger XY YQ) N
  have TY : Close m (guess T) (guess (rat y)) :=
    RealFineClose0420.common M PL QU (TubePatch.smaller PX XY) YQ N
  have noL : ¬less T (rat x) := fun e => NX (CutHost.right.mp e)
  have noR : ¬less (rat y) T := fun e => NY (CutHost.left.mp e)
  apply AnchoredStableBracket0500.squashCases noL noR
  intro C
  exact bad (AnchoredFlat0450.bracket E (CutHost.embed.mpr strict) C
    (fun A => H (rat x) (chartRat AX (FamilyFTC.trans XY YB)) (.inr A) TX)
    (fun B => H (rat y) (chartRat (FamilyFTC.trans AX XY) YB) (.inl B) TY))

private theorem fold {P : Point → Point} {e : Int} (E : 0<e) {x y : Value}
    (D : CompletedGauge.Division (fun x y => lt x y → ¬¬Certified P E (rat x) (rat y)) x y)
    (XY : lt x y) : ¬¬Certified P E (rat x) (rat y) := by
  induction D with
  | leaf H => exact H XY
  | split _ _ L R =>
    have H := SignedMidpointStep.halves XY
    intro bad
    exact L H.1 (fun l => R H.2 (fun r => bad (join E (CutHost.embed.mpr H.1) (CutHost.embed.mpr H.2) l r)))

theorem rationalFlat {P : Point → Point} {a b : Value} (AB : lt a b)
    (bar : GaugeBar.Bar a b) (D : AnchoredZero P a b) :
    Agree (guess (P (rat a))) (guess (P (rat b))) := by
  apply ZeroDerivativeUniform0430.cancel
  change Agree (increment P (rat a) (rat b)) Z
  have H0 (j : Int) (J : 0<j) : ¬¬Close j (increment P (rat a) (rat b)) Z := by
    intro bad
    obtain ⟨K,K0,W⟩ := WeightedReal0420.namedBox a b
    have J2 : 0<2*j := Int.mul_pos (by decide) J
    have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
    let e := (2*(2*(2*(2*j))))*(K+K)+1
    have E : 0<e := Int.add_pos_of_nonneg_of_pos
      (Int.mul_nonneg
        (Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.le_of_lt J4)))
        (Int.add_nonneg (Int.le_of_lt K0) (Int.le_of_lt K0))) (by decide)
    apply fold E (divide (Int.le_of_lt AB) bar D E) AB
    rintro ⟨H,S,R,RS,I,ZS,C⟩
    have IW := W (rat a) (rat b)
      (ChartFreeDirectedFTC.inside_rat (SignedOrderCore.refl _) (Int.le_of_lt AB))
      (ChartFreeDirectedFTC.inside_rat (Int.le_of_lt AB) (SignedOrderCore.refl _))
    have V := WeightedReal0420.closeCell E J4 C (RealGrid.supply (rat a)) (RealGrid.supply (rat b))
      (WeightedReal0420.ordered (WindowRate.wide (CutHost.embed.mpr AB))) IW R.2 RS.2 (Int.le_refl e)
    exact bad (NamedContinuity.join R.1 (NamedContinuity.close_of_agree (show Agree _ _ from ⟨I.2,I.1⟩) J2)
      (NamedContinuity.join RS.1 V (NamedContinuity.close_of_agree ZS J4)))
  have H (j : Int) (J : 0<j) : Close j (increment P (rat a) (rat b)) Z := by
    have I : Ready (increment P (rat a) (rat b)) :=
      ⟨PrimitiveIncrement.supply (RealGrid.supply (P (rat b))) (RealGrid.supply (P (rat a))),
       PrimitiveIncrement.below (RealGrid.ready (P (rat b))).2 (RealGrid.ready (P (rat a))).2⟩
    have J4 : 0<2*(2*j) := Int.mul_pos (by decide) (Int.mul_pos (by decide) J)
    exact UniformDerivativeContinuity0440.bySides I zReady J
      (S:=Close (2*(2*j)) (increment P (rat a) (rat b)) Z) (fun X => X)
      (fun X => False.elim (H0 _ J4 X))
  exact ⟨fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun y x Y X => (N x y X Y).1⟩⟩

#print axioms divide
#print axioms rationalFlat
end CoefficientPole.AnchoredFlatConstructive0500
