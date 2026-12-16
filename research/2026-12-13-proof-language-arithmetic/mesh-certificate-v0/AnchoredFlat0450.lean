import PointLocalRationalConstant0445
import SignedMidpointStep1915
set_option autoImplicit false
namespace CoefficientPole.AnchoredFlat0450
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

def z : Point := rat (atom 0)
def Z : Family := constant (atom 0)

/-- Ordinary anchored derivative: only one nearby endpoint moves. -/
def AnchoredZero (P : Point → Point) (a b : Value) : Prop :=
  ∀ T, HeightWindow a b T → ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ U,
    HeightWindow a b U → (less T U ∨ less U T) →
    Close m (guess T) (guess U) → Close e (guess z) (secant P T U)

def Certified (P : Point → Point) {e : Int} (E : 0<e) (A B : Point) : Prop :=
  ∃ H S : Family, Ready H ∧ Ready S ∧ Agree H (increment P A B) ∧
    Agree S Z ∧ Cell E (guess A) (guess B) H S

private theorem zReady : Ready Z := AnchoredRateCongruence0410.zeroReady

private theorem zPair : Agree (pair Z Z) Z := by
  apply CofinalSameAgreement0215.agree (PiecewiseMesh.close zReady.2 zReady.2) zReady.2
  intro n
  have H : Late Z n (atom 0) := ⟨n,Nat.le_refl _,rfl⟩
  exact ⟨_,atom 0,PiecewiseMesh.assemble H H,H,rfl⟩

private theorem leaf {P : Point → Point} {A B : Point} {e : Int} (E : 0<e)
    (AB : less A B) (H : Close e (guess z) (secant P A B)) : Certified P E A B := by
  have a := RealGrid.ready (P A)
  have b := RealGrid.ready (P B)
  have R : Ready (increment P A B) :=
    ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.below b.2 a.2⟩
  have S := RealGrid.weight A B z
  have Q : Agree (score A B z) Z := by
    apply CofinalSameAgreement0215.agree S.2 zReady.2
    intro n
    obtain ⟨x,X⟩ := RealGrid.supply A n
    obtain ⟨y,Y⟩ := RealGrid.supply B n
    exact ⟨_,atom 0,⟨n,Nat.le_refl _,x,y,atom 0,X,Y,RealGrid.fixed (atom 0) n,rfl⟩,
      ⟨n,Nat.le_refl _,rfl⟩,by simp only [AdjacentSplice.Same,WindowSlope.area,atom,Int.mul_zero,Int.zero_mul]⟩
  exact ⟨_,_,R,S,⟨R.2,R.2⟩,Q,WeightedReal0420.ofRate E a.1 b.1
    (RealGrid.supply z) (WindowRate.wide AB) (NamedContinuity.reverse H)⟩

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

/-- No trichotomy is hidden in the bookkeeping. This explicitly
    consumes the three possible positions of the tag. -/
theorem bracket {P : Point → Point} {A T B : Point} {e : Int} (E : 0<e)
    (AB : less A B) (casesT : A=T ∨ T=B ∨ (less A T ∧ less T B))
    (L : less A T → Close e (guess z) (secant P T A))
    (R : less T B → Close e (guess z) (secant P T B)) : Certified P E A B := by
  rcases casesT with R0|R1|R2
  · subst A
    exact leaf E AB (R AB)
  · subst T
    exact leaf E AB (SignedQuotient.change_side.mp (L AB))
  · exact join E R2.1 R2.2
      (leaf E R2.1 (SignedQuotient.change_side.mp (L R2.1))) (leaf E R2.2 (R R2.2))

/-- Rational bisection partition from anchored derivatives. Only the
    tag-position case split uses classical logic in this version. -/
theorem divide {P : Point → Point} {a b : Value} (AB : le a b)
    (bar : GaugeBar.Bar a b) (D : AnchoredZero P a b) {e : Int} (E : 0<e) :
    CompletedGauge.Division (fun x y => lt x y → Certified P E (rat x) (rat y)) a b := by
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
  have TX : Close m (guess T) (guess (rat x)) :=
    RealFineClose0420.common M PL QU PX (TubePatch.larger XY YQ) N
  have TY : Close m (guess T) (guess (rat y)) :=
    RealFineClose0420.common M PL QU (TubePatch.smaller PX XY) YQ N
  have noL : ¬less T (rat x) := fun e => NX (CutHost.right.mp e)
  have noR : ¬less (rat y) T := fun e => NY (CutHost.left.mp e)
  have Cases : rat x = T ∨ T = rat y ∨ (less (rat x) T ∧ less T (rat y)) := by
    classical
    by_cases L : less (rat x) T
    · by_cases R : less T (rat y)
      · exact .inr (.inr ⟨L,R⟩)
      · exact .inr (.inl (CutHost.extensional _ _ (CutHost.tight R noR)))
    · exact .inl (CutHost.extensional _ _ (CutHost.tight L noL))
  exact bracket E (CutHost.embed.mpr strict) Cases
    (fun A => H (rat x) (chartRat AX (FamilyFTC.trans XY YB)) (.inr A) TX)
    (fun B => H (rat y) (chartRat (FamilyFTC.trans AX XY) YB) (.inl B) TY)

private theorem fold {P : Point → Point} {e : Int} (E : 0<e) {x y : Value}
    (D : CompletedGauge.Division (fun x y => lt x y → Certified P E (rat x) (rat y)) x y)
    (XY : lt x y) : Certified P E (rat x) (rat y) := by
  induction D with
  | leaf H => exact H XY
  | split _ _ L R =>
    have H := SignedMidpointStep.halves XY
    exact join E (CutHost.embed.mpr H.1) (CutHost.embed.mpr H.2) (L H.1) (R H.2)

theorem rationalFlat {P : Point → Point} {a b : Value} (AB : lt a b)
    (bar : GaugeBar.Bar a b) (D : AnchoredZero P a b) :
    Agree (guess (P (rat a))) (guess (P (rat b))) := by
  apply ZeroDerivativeUniform0430.cancel
  change Agree (increment P (rat a) (rat b)) Z
  have H (j : Int) (J : 0<j) : Close j (increment P (rat a) (rat b)) Z := by
    obtain ⟨K,K0,W⟩ := WeightedReal0420.namedBox a b
    have J2 : 0<2*j := Int.mul_pos (by decide) J
    have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
    let e := (2*(2*(2*(2*j))))*(K+K)+1
    have E : 0<e := Int.add_pos_of_nonneg_of_pos
      (Int.mul_nonneg
        (Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.le_of_lt J4)))
        (Int.add_nonneg (Int.le_of_lt K0) (Int.le_of_lt K0))) (by decide)
    obtain ⟨H,S,R,RS,I,ZS,C⟩ := fold E (divide (Int.le_of_lt AB) bar D E) AB
    have IW := W (rat a) (rat b)
      (ChartFreeDirectedFTC.inside_rat (SignedOrderCore.refl _) (Int.le_of_lt AB))
      (ChartFreeDirectedFTC.inside_rat (Int.le_of_lt AB) (SignedOrderCore.refl _))
    have V := WeightedReal0420.closeCell E J4 C (RealGrid.supply (rat a)) (RealGrid.supply (rat b))
      (WeightedReal0420.ordered (WindowRate.wide (CutHost.embed.mpr AB))) IW R.2 RS.2 (Int.le_refl e)
    exact NamedContinuity.join R.1 (NamedContinuity.close_of_agree (show Agree _ _ from ⟨I.2,I.1⟩) J2)
      (NamedContinuity.join RS.1 V (NamedContinuity.close_of_agree ZS J4))
  exact ⟨fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun y x Y X => (N x y X Y).1⟩⟩

#print axioms bracket
#print axioms divide
#print axioms rationalFlat
end CoefficientPole.AnchoredFlat0450
