import AnchoredRealConstantConstructive0500
import AnchoredStableBracket0500
import UniformAnchoredRealConstant0505
set_option autoImplicit false
namespace CoefficientPole.FiniteAnchoredGauge0510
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
open UniformAnchoredFlat0505 (UniformAnchoredZero)
open RealGrid (Fine)

def Adequate (P : Point → Point) (a b : Value) (T : Point) (e m : Int) : Prop :=
  ∀ U, HeightWindow a b U → (less T U ∨ less U T) →
    Close m (guess T) (guess U) → Close e (guess z) (secant P T U)

/-- Concrete finite gauge: the positions/features of only its own
    finitely many tags are certified. No common radius, bar, decision
    on a real tag's position, or derivative outside those tags. -/
inductive Mesh (P : Point → Point) (a b : Value) (e : Int) : Value → Value → Prop where
  | leaf {x y : Value} {T : Point} {m : Int} :
      lt x y → HeightWindow a b (rat x) → HeightWindow a b (rat y) →
      Tagged (rat x) T (rat y) → 0<m → Fine m (rat x) (rat y) →
      Adequate P a b T e m → Mesh P a b e x y
  | join {x y z : Value} : Mesh P a b e x y → Mesh P a b e y z → Mesh P a b e x z

theorem ordered {P : Point → Point} {a b x y : Value} {e : Int}
    (D : Mesh P a b e x y) : less (rat x) (rat y) := by
  induction D with
  | leaf XY => exact CutHost.embed.mpr XY
  | join _ _ L R => exact CutHost.trans L R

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


theorem fold {P : Point → Point} {a b x y : Value} {e : Int} (E : 0<e)
    (D : Mesh P a b e x y) : ¬¬Certified P E (rat x) (rat y) := by
  induction D with
  | @leaf x y T m XY HX HY Tag MP FM Adeq =>
    have XY' := CutHost.embed.mpr XY
    have C := RealFineClose0420.ends MP XY' FM Tag
    have noL : ¬less T (rat x) := fun ⟨p,U,L⟩ => T.core.apart p (Tag.1 p L) U
    have noR : ¬less (rat y) T := fun ⟨p,U,L⟩ => T.core.apart p L (Tag.2 p U)
    intro bad
    apply AnchoredStableBracket0500.squashCases noL noR
    intro K
    exact bad (AnchoredFlat0450.bracket E XY' K (fun h => Adeq _ HX (.inr h) C.1)
      (fun h => Adeq _ HY (.inl h) C.2))
  | join L R IL IR =>
    intro bad
    exact IL (fun l => IR (fun r => bad (join E (ordered L) (ordered R) l r)))

theorem rationalCompare {P : Point → Point} {outerL outerR a b : Value} (AB : lt a b)
    (D : ∀ e : Int, 0<e → Mesh P outerL outerR e a b) :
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
    apply fold E (D e E)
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



def PrefixMeshes (P : Point → Point) (a b : Value) : Prop :=
  ∀ x : Value, lt a x → le x b → ∀ e : Int, 0<e → Mesh P a b e a x

/-- A shared anchored radius supplies the finite certificate interface,
    using rational left-endpoint tags; the reverse conversion is not
    needed by the finite-gauge proof. -/
theorem prefixOfUniform {P : Point → Point} {a b : Value} (D : UniformAnchoredZero P a b) :
    PrefixMeshes P a b := by
  intro t AT TB e E
  obtain ⟨m,M,H⟩ := D e E
  let dummy : RationalDensity.Graph := fun _ _ => True
  have G : RationalDensity.Dense dummy a t :=
    fun q _ _ A B LT UT => ⟨q,atom 0,A,B,LT,UT,True.intro⟩
  obtain ⟨v,V⟩ := OrdinaryTag.make AT G m
  have W {t : Value} (A : le a t) (B : le t b) : HeightWindow a b (rat t) :=
    ⟨fun H => Int.not_lt.mpr A (CutHost.embed.mp H),fun H => Int.not_lt.mpr B (CutHost.embed.mp H)⟩
  have prove {x y v : Value} (S : OrdinaryTag.Sum dummy m x y v)
      (AX : le a x) (YB : le y b) : Mesh P a b e x y := by
    induction S with
    | @leaf x y t v XY F _ _ _ =>
      have XX := W AX (FamilyFTC.trans (Int.le_of_lt XY) YB)
      have YY := W (FamilyFTC.trans AX (Int.le_of_lt XY)) YB
      have Tag : Tagged (rat x) (rat x) (rat y) :=
        ⟨fun _ P => P,fun _ Q => TubePatch.larger (Int.le_of_lt XY) Q⟩
      exact Mesh.leaf XY XX YY Tag M (RealGrid.fine_rat M XY F) (fun U HU XU N => H _ U XX HU XU N)
    | @join x c y v w L R LH RH =>
      have LC := OrdinaryTag.positive_span L
      have RC := OrdinaryTag.positive_span R
      exact Mesh.join (LH AX (FamilyFTC.trans (Int.le_of_lt RC) YB))
        (RH (FamilyFTC.trans AX (Int.le_of_lt LC)) YB)
  exact prove V (SignedOrderCore.refl _) TB

open SignedOrderCore (weak)

private theorem sameUnlessOrdered {X Y : Point} (E : ¬(less X Y ∨ less Y X)) : X=Y :=
  CutHost.extensional X Y (CutHost.tight (fun L => E (.inl L)) (fun R => E (.inr R)))

private theorem chartRat {a b x : Value} (AX : le a x) (XB : le x b) :
    HeightWindow a b (rat x) :=
  ⟨fun H => Int.not_lt.mpr AX (CutHost.embed.mp H),
    fun H => Int.not_lt.mpr XB (CutHost.embed.mp H)⟩

private theorem rationalAgreement (x : Value) : Agree (constant x) (guess (rat x)) := by
  have R := RealGrid.ready (rat x)
  have C : RelationalTail.Cauchy (constant x) := by
    intro j J
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ E
    exact Int.lt_irrefl _ (RelationalTail.pos J E)
  exact CofinalSameAgreement0215.agree C R.2
    (fun n => ⟨x,x,⟨n,Nat.le_refl _,rfl⟩,RealGrid.fixed x n,rfl⟩)

private theorem rationalProbe {a b : Value} (AB : le a b) {X : Point} (HX : HeightWindow a b X)
    {j : Int} (J : 0<j) :
    ∃ x : Value, le a x ∧ le x b ∧ Close j (guess X) (guess (rat x)) := by
  have R := RealGrid.ready X
  have I := RealExpConvergence0425.inside HX
  have C : NamedContinuity.Center a b (guess X) := ⟨R.1,R.2,
    fun p P => (RealGrid.tests X p).1.mpr (I.1 p P),
    fun q Q => (RealGrid.tests X q).2.mpr (I.2 q Q)⟩
  have J2 := Int.mul_pos (by decide : (0:Int)<2) J
  obtain ⟨x,L,U,W⟩ := NamedContinuity.approximate AB C J2
  exact ⟨x,L,U,NamedContinuity.join (show RelationalTail.Supply (constant x) from fun n =>
    ⟨x,n,Nat.le_refl _,rfl⟩) W (NamedContinuity.close_of_agree (rationalAgreement x) J2)⟩

private theorem rationalBase {P : Point → Point} {a b x : Value}
    (B : PrefixMeshes P a b)
    (AX : le a x) (XB : le x b) :
    Agree (guess (P (rat a))) (guess (P (rat x))) := by
  by_cases AX' : a.v*x.d<x.v*a.d
  · exact rationalCompare AX' (fun e E => B x AX' XB e E)
  have E : rat a=rat x := sameUnlessOrdered (fun H =>
    H.elim (fun T => AX' (CutHost.embed.mp T)) (fun T => Int.not_lt.mpr AX (CutHost.embed.mp T)))
  rw [E]
  exact ⟨(RealGrid.ready _).2,(RealGrid.ready _).2⟩

/-- Prefix exhibits determine all completed values by local anchored
    continuity and rational density. No chart-level Bar is needed. -/
theorem fromAnchor {P : Point → Point} {a b : Value}
    (AB : lt a b) (B : PrefixMeshes P a b) (D : AnchoredZero P a b)
    {X : Point} (HX : HeightWindow a b X) :
    Agree (guess (P X)) (guess (P (rat a))) := by
  have C (j : Int) (J : 0<j) : Close j (guess (P X)) (guess (P (rat a))) := by
    have J2 := Int.mul_pos (by decide : (0:Int)<2) J
    obtain ⟨m,MP,M⟩ := AnchoredRealConstantConstructive0500.continuousAt D HX J2
    obtain ⟨x,L,U,N⟩ := rationalProbe (weak AB) HX MP
    have Q := M (rat x) (chartRat L U) N
    have E := rationalBase B L U
    exact NamedContinuity.join (RealGrid.supply (P (rat x))) Q
      (NamedContinuity.close_of_agree ⟨E.2,E.1⟩ J2)
  exact ⟨fun j J => let ⟨n,N⟩ := C j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := C j J; ⟨n,fun x y X Y => (N y x Y X).1⟩⟩

theorem agreement {P : Point → Point} {a b : Value}
    (AB : lt a b) (B : PrefixMeshes P a b) (D : AnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) :
    Agree (guess (P X)) (guess (P Y)) := by
  have L := fromAnchor AB B D HX
  have R := fromAnchor AB B D HY
  exact NamedGraph.trans (RealGrid.supply (P (rat a))) L ⟨R.2,R.1⟩

theorem constantOn {P : Point → Point} {a b : Value}
    (AB : lt a b) (B : PrefixMeshes P a b) (D : AnchoredZero P a b)
    {X Y : Point} (HX : HeightWindow a b X) (HY : HeightWindow a b Y) : P X=P Y :=
  IntegratingFactor0435.eqOfAgree (agreement AB B D HX HY)

#print axioms prefixOfUniform
#print axioms fold
#print axioms rationalCompare
#print axioms constantOn
end CoefficientPole.FiniteAnchoredGauge0510
