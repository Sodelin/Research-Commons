import NamedTernaryContinuity0215
import ActualDerivativeLimit0210
import CofinalSameAgreement0215
import TernarySecantControl0215
import TernarySecantGuard0215
set_option autoImplicit false
namespace CoefficientPole.CompletedOffCenterSecant0215
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late)
open NamedContinuity (Center approximate)
open NamedGraph (Agree constant)
open DerivativeSeriesChart0155 (Chart)
open NamedLeadingBivariate0010 (suffix suffixControl)
open NamedBivariateGuard0030 (quotient)
open NamedTernaryPolynomial0215 (evaluate)
open CompletedHornerArithmetic0055 (sum sumCauchy productCauchy)
open SymbolicResidual0015 (disp)
open WindowOscillation (InWindow)
open WindowSlope (area)
open MetricChart (Close)
open SignedOrderCore (positive mulPos)
open AdjacentSplice (Same)
local notation "M" => RealLinear.mul

def slope (p q : Row) (l k : Nat) (a b : Value) (X Y Z : Family) :=
  evaluate a b (OffCenterQuotientSecant0200.read p q l k) X Y Z

def value (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) :=
  NamedBivariatePolynomial0030.evaluate a b (quotient (suffix p l) (suffix q k)) X Y

def delta (a b : Value) (Y Z : Family) := NamedBivariatePolynomial0030.evaluate a b disp Y Z

theorem completeValue (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y) :
    Supply (value p q l k a b X Y) ∧ Cauchy (value p q l k a b X Y) := by
  have H := mulPos (positive 1) (mulPos (positive 1) C.2.1)
  apply NamedBivariateGuard0030.completion O C.1 HY (suffixControl p l) (suffixControl q k) H
  refine ⟨0,?_⟩
  rintro _ ⟨i,_,x,y,XW,YW,_,_,rfl⟩
  exact SquarefreeGuardTransfer.same_away H (HigherQuotientRemainder0050.evalSlots q k x y)
    (DerivativeChartGuards0210.fromChart p q l k C x y XW YW).2

/-- The two endpoint values and the displacement may be evaluated
    independently; a common exact witness suffices to identify the increment. -/
theorem exactOfCauchy (p q : Row) (l k : Nat) {a b : Value} {X Y Z : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HY : Center a b Y) (HZ : Center a b Z)
    (SC : Cauchy (slope p q l k a b X Y Z)) :
    Agree (RealLinear.product (delta a b Y Z) (slope p q l k a b X Y Z))
      (sum (value p q l k a b X Z) (OrientedCut.reverse (value p q l k a b X Y))) := by
  have SS := NamedTernaryPolynomial0215.supply (F:=OffCenterQuotientSecant0200.read p q l k) O C.1 HY HZ
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O HY HZ
  obtain ⟨_,YC⟩ := completeValue p q l k O C HY
  obtain ⟨_,ZC⟩ := completeValue p q l k O C HZ
  apply CofinalSameAgreement0215.agree (productCauchy DS SS DC SC) (sumCauchy ZC (OrientedCut.cauchy YC))
  intro i
  obtain ⟨x,XL,XU,CX⟩ := approximate O C.1 (positive i)
  obtain ⟨y,YL,YU,CY⟩ := approximate O HY (positive i)
  obtain ⟨z,ZL,ZU,CZ⟩ := approximate O HZ (positive i)
  let f := quotient (suffix p l) (suffix q k)
  let b0 := OffCenterQuotientSecant0200.read p q l k x y z
  have D : Late (delta a b Y Z) i (disp y z) := ⟨i,Nat.le_refl _,y,z,⟨YL,YU⟩,⟨ZL,ZU⟩,CY,CZ,rfl⟩
  have B : Late (slope p q l k a b X Y Z) i b0 := ⟨i,Nat.le_refl _,x,y,z,⟨XL,XU⟩,⟨YL,YU⟩,⟨ZL,ZU⟩,CX,CY,CZ,rfl⟩
  have V : Late (value p q l k a b X Y) i (f x y) :=
    ⟨i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,CX,CY,rfl⟩
  have W : Late (value p q l k a b X Z) i (f x z) :=
    ⟨i,Nat.le_refl _,x,z,⟨XL,XU⟩,⟨ZL,ZU⟩,CX,CZ,rfl⟩
  have A : Same (M (disp y z) b0) (area y z b0) := by
    rw [TernarySecantControl0215.areaEq]; rfl
  refine ⟨_,_,(RealLinear.center _ _).pack _ _ _ D B,
    ⟨i,Nat.le_refl _,_,_,W,OrientedCut.late.mpr ⟨_,V,rfl⟩,rfl⟩,?_⟩
  exact AdjacentSplice.same_trans A
    (TernarySecantGuard0215.exactFromChart p q l k C x y z ⟨XL,XU⟩ ⟨YL,YU⟩ ⟨ZL,ZU⟩)

theorem diagonalOfCauchy (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HY : Center a b Y) (S : Cauchy (slope p q l k a b X Y Y)) :
    Agree (slope p q l k a b X Y Y) (CompletedActualDerivative0200.name p q l k a b X Y) := by
  apply CofinalSameAgreement0215.agree S (ActualDerivativeLimit0210.certified p q l k O C HY).2.1
  intro i
  obtain ⟨x,XL,XU,CX⟩ := approximate O C.1 (positive i)
  obtain ⟨y,YL,YU,CY⟩ := approximate O HY (positive i)
  exact ⟨_,_,⟨i,Nat.le_refl _,x,y,y,⟨XL,XU⟩,⟨YL,YU⟩,⟨YL,YU⟩,CX,CY,CY,rfl⟩,
    ⟨i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,CX,CY,rfl⟩,OffCenterQuotientSecant0200.diagonal p q l k x y⟩

theorem complete (p q : Row) (l k : Nat) {a b : Value} {X Y Z : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HY : Center a b Y) (HZ : Center a b Z) :
    Supply (slope p q l k a b X Y Z) ∧ Cauchy (slope p q l k a b X Y Z) :=
  NamedTernaryPolynomial0215.completion (TernarySecantGuard0215.secantControl p q l k C) O C.1 HY HZ

theorem exactIncrement (p q : Row) (l k : Nat) {a b : Value} {X Y Z : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HY : Center a b Y) (HZ : Center a b Z) :
    Agree (RealLinear.product (delta a b Y Z) (slope p q l k a b X Y Z))
      (sum (value p q l k a b X Z) (OrientedCut.reverse (value p q l k a b X Y))) :=
  exactOfCauchy p q l k O C HY HZ (complete p q l k O C HY HZ).2

theorem diagonal (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y) :
    Agree (slope p q l k a b X Y Y) (CompletedActualDerivative0200.name p q l k a b X Y) :=
  diagonalOfCauchy p q l k O C HY (complete p q l k O C HY HY).2

/-- The genuine two-point slope tends to the identified quotient-rule
    derivative as both endpoints approach a completed point in the chart.
    The endpoint separation is never inverted. -/
theorem approaches (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ U V, Center a b U → Center a b V → Close r Y U → Close r Y V →
      Close j (CompletedActualDerivative0200.name p q l k a b X Y) (slope p q l k a b X U V) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R,T⟩ := NamedTernaryContinuity0215.continuity (TernarySecantGuard0215.secantControl p q l k C) J2
  refine ⟨r,R,fun U V HU HV CYU CYV => ?_⟩
  have X0 := C.1
  have CX := NamedContinuity.close_of_agree (show Agree X X from ⟨X0.2.1,X0.2.1⟩) R
  have D := NamedContinuity.close_of_agree (diagonal p q l k O C HY) J2
  exact NamedContinuity.join (complete p q l k O C HY HY).1 (NamedContinuity.reverse D)
    (T X Y Y X U V X0.1 HY.1 HY.1 X0.1 HU.1 HV.1 CX CYU CYV)

/-- The series readout and both-endpoint secant proof live on one derived
    chart at any certified completed root with its exact order. -/
theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ Y, Center u v Y →
        (Agree (CompletedSequenceLimit0155.name (DerivativeSeriesLimit0155.series p q l k u v X Y))
          (CompletedActualDerivative0200.name p q l k u v X Y)) ∧
        (∀ j : Int, 0<j → ∃ r : Int, 0<r ∧ ∀ U V, Center u v U → Center u v V →
          Close r Y U → Close r Y V →
          Close j (CompletedActualDerivative0200.name p q l k u v X Y) (slope p q l k u v X U V)) := by
  obtain ⟨u,v,s,P,N,A,B,F,C⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB D K
  have O := SignedOrderCore.weak B
  exact ⟨u,v,A,B,F,C.1,fun Y HY => ⟨(ActualDerivativeLimit0210.certified p q l k O C HY).2.2.2,
    fun _ J => approaches p q l k O C HY J⟩⟩

#print axioms atRoot
#print axioms approaches
#print axioms complete
#print axioms exactIncrement
#print axioms diagonal
#print axioms exactOfCauchy
#print axioms diagonalOfCauchy
end CoefficientPole.CompletedOffCenterSecant0215
