import AnchoredFlat0450
set_option autoImplicit false
namespace CoefficientPole.UniformAnchoredFlat0505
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

/-- The modulus is shared by all anchor points, but only the other
    endpoint moves in the derivative test. -/
def UniformAnchoredZero (P : Point → Point) (a b : Value) : Prop :=
  ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ T U,
    HeightWindow a b T → HeightWindow a b U → (less T U ∨ less U T) →
    Close m (guess T) (guess U) → Close e (guess z) (secant P T U)

private def dummy : RationalDensity.Graph := fun _ _ => True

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

theorem cover {P : Point → Point} {a b : Value} (AB : lt a b)
    (D : UniformAnchoredZero P a b) {e : Int} (E : 0<e) : Certified P E (rat a) (rat b) := by
  obtain ⟨m,M,H⟩ := D e E
  have G : RationalDensity.Dense dummy a b :=
    fun t _ _ A B LT UT => ⟨t,atom 0,A,B,LT,UT,True.intro⟩
  obtain ⟨v,V⟩ := OrdinaryTag.make AB G m
  have W {t : Value} (A : le a t) (B : le t b) : HeightWindow a b (rat t) :=
    ⟨fun H => Int.not_lt.mpr A (CutHost.embed.mp H),fun H => Int.not_lt.mpr B (CutHost.embed.mp H)⟩
  have prove {x y v : Value} (S : OrdinaryTag.Sum dummy m x y v)
      (AX : le a x) (YB : le y b) : Certified P E (rat x) (rat y) := by
    induction S with
    | @leaf x y t v XY F _ _ _ =>
      have XY' := CutHost.embed.mpr XY
      have Tag : Tagged (rat x) (rat x) (rat y) :=
        ⟨fun _ P => P,fun _ Q => TubePatch.larger (Int.le_of_lt XY) Q⟩
      have Near := (RealFineClose0420.ends M XY' (RealGrid.fine_rat M XY F) Tag).2
      have B := H (rat x) (rat y)
        (W AX (FamilyFTC.trans (Int.le_of_lt XY) YB))
        (W (FamilyFTC.trans AX (Int.le_of_lt XY)) YB) (.inl XY') Near
      exact AnchoredFlat0450.bracket (T:=rat x) E XY' (.inl rfl)
        (fun K => False.elim (by obtain ⟨p,U,L⟩ := K; exact (rat x).core.apart p L U)) (fun _ => B)
    | @join x c y v w L R LH RH =>
      have LC := OrdinaryTag.positive_span L
      have RC := OrdinaryTag.positive_span R
      exact join E (CutHost.embed.mpr LC) (CutHost.embed.mpr RC)
        (LH AX (FamilyFTC.trans (Int.le_of_lt RC) YB))
        (RH (FamilyFTC.trans AX (Int.le_of_lt LC)) YB)
  exact prove V (SignedOrderCore.refl _) (SignedOrderCore.refl _)

theorem rationalFlat {P : Point → Point} {a b : Value} (AB : lt a b)
    (D : UniformAnchoredZero P a b) :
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
    obtain ⟨H,S,R,RS,I,ZS,C⟩ := cover AB D E
    have IW := W (rat a) (rat b)
      (ChartFreeDirectedFTC.inside_rat (SignedOrderCore.refl _) (Int.le_of_lt AB))
      (ChartFreeDirectedFTC.inside_rat (Int.le_of_lt AB) (SignedOrderCore.refl _))
    have V := WeightedReal0420.closeCell E J4 C (RealGrid.supply (rat a)) (RealGrid.supply (rat b))
      (WeightedReal0420.ordered (WindowRate.wide (CutHost.embed.mpr AB))) IW R.2 RS.2 (Int.le_refl e)
    exact NamedContinuity.join R.1 (NamedContinuity.close_of_agree (show Agree _ _ from ⟨I.2,I.1⟩) J2)
      (NamedContinuity.join RS.1 V (NamedContinuity.close_of_agree ZS J4))
  exact ⟨fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun y x Y X => (N x y X Y).1⟩⟩

#print axioms cover
#print axioms rationalFlat
end CoefficientPole.UniformAnchoredFlat0505
