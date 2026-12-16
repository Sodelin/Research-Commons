import CompletedIntegratedSeries0245
import OrientedJointQuotientFTC0225
set_option autoImplicit false
namespace CoefficientPole.OrientedValueIntegral0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open OrientedJointQuotientFTC0225 (Orientation)
open OrientedCut (reverse)
open CompletedQuotientMesh0245 (actual increment)
open MetricChart (Close)

def read (p q : Row) (l k : Nat) (a b : Value) (X : Family)
    {U V : Family} (D : Orientation U V) : Family :=
  match D with
  | .forward _ => actual p q l k a b X U V
  | .backward _ => reverse (actual p q l k a b X V U)
  | .zero _ => constant (atom 0)

theorem reverseClose {F G : Family} {j : Int} (H : Close j F G) :
    Close j (reverse F) (reverse G) := by
  obtain ⟨n,N⟩ := H
  refine ⟨n,fun x y X Y => ?_⟩
  obtain ⟨u,U,rfl⟩ := OrientedCut.late.mp X
  obtain ⟨v,V,rfl⟩ := OrientedCut.late.mp Y
  have K := N u v U V
  exact ⟨fun h => K.2 (OrientedCut.reflected.mp h),
    fun h => K.1 (OrientedCut.reflected.mp h)⟩

theorem ready (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (D : Orientation U V) : Supply (read p q l k a b X D) ∧ Cauchy (read p q l k a b X D) := by
  cases D with
  | forward S =>
    have R := CompletedQuotientMesh0245.complete p q l k O C HU HV S
    exact ⟨R.1,R.2.1⟩
  | backward S =>
    have R := CompletedQuotientMesh0245.complete p q l k O C HV HU S
    exact ⟨OrientedCut.supply R.1,OrientedCut.cauchy R.2.1⟩
  | zero _ =>
    let z := atom 0
    have Z := BernsteinLocalMargin2140.rationalCenter (a:=z) (b:=z) (x:=z)
      ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
    exact ⟨Z.1,Z.2.1⟩

theorem finiteReady (p q : Row) (l k m : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y) :
    RateGate.Ready (NamedBivariatePolynomial0030.evaluate a b
      (FiniteTaylorJetFTC0230.atPoint (IntegratedTaylorJet0245.rowList p q l k m)) X Y) :=
  NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl (IntegratedTaylorJet0245.rowControl p q l k m C)
      CompletedTaylorCleared0055.dispControl) O C.1 HY

theorem uniform (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) {j : Int} (J : 0<j) :
    ∃ d : Nat, ∀ m, d ≤ m → ∀ U V, Center a b U → Center a b V → ∀ D : Orientation U V,
      Close j (increment p q l k m a b X U V) (read p q l k a b X D) := by
  have J2 := SignedOrderCore.mulPos (SignedOrderCore.positive 1) J
  obtain ⟨d,L⟩ := CompletedQuotientMesh0245.uniform p q l k O C J2
  refine ⟨d,fun m M U V HU HV D => ?_⟩
  obtain ⟨US,UC⟩ := finiteReady p q l k m O C HU
  obtain ⟨VS,VC⟩ := finiteReady p q l k m O C HV
  have weaken {F G : Family} (S : Supply G) (C0 : Cauchy G) (H : Close (2*j) F G) :
      Close j F G :=
    NamedContinuity.join S H (NamedContinuity.close_of_agree ⟨C0,C0⟩ J2)
  cases D with
  | forward S =>
    have A := CompletedQuotientMesh0245.complete p q l k O C HU HV S
    exact weaken A.1 A.2.1 (L m M U V HU HV S)
  | backward S =>
    have E := OrientedCompletedIncrement0225.opposite US VS UC VC
    exact NamedContinuity.join (OrientedCut.supply (PrimitiveIncrement.supply US VS))
      (NamedContinuity.close_of_agree ⟨E.2,E.1⟩ J2) (reverseClose (L m M V U HV HU S))
  | zero E =>
    have Eq := NamedBivariatePolynomial0030.congr
      (CompletedTaylorCleared0055.evalControl (IntegratedTaylorJet0245.rowControl p q l k m C)
        CompletedTaylorCleared0055.dispControl) C.1.1 C.1.1 HU.1 HV.1 ⟨C.1.2.1,C.1.2.1⟩ E
    have T := OrientedCompletedIncrement0225.zero US UC Eq
    exact NamedContinuity.close_of_agree ⟨T.2,T.1⟩ J

#print axioms ready
#print axioms uniform
end CoefficientPole.OrientedValueIntegral0250
