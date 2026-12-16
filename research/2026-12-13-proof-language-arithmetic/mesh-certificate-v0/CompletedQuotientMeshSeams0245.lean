import CompletedQuotientMesh0245
import TubeCocycle
set_option autoImplicit false
namespace CoefficientPole.CompletedQuotientMeshSeams0245
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy Lower Upper lower_cutoff)
open CompletedConvergenceAlias0110 (Converges)
open NamedContinuity (Center)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open SignedOrderCore (positive mulPos)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open CompletedQuotientMesh0245 (actual increment)
open MovingSeam (PlusCuts)

theorem pairConverges {F G : Nat → Family} {L R : Family}
    (H : Converges F L) (K : Converges G R) : Converges (fun m => pair (F m) (G m)) (pair L R) := by
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨d,D⟩ := H _ J2
  obtain ⟨e,E⟩ := K _ J2
  refine ⟨max d e,fun m M => ?_⟩
  obtain ⟨p,P⟩ := D m (Nat.le_trans (Nat.le_max_left d e) M)
  obtain ⟨q,Q⟩ := E m (Nat.le_trans (Nat.le_max_right d e) M)
  refine ⟨max p q,?_⟩
  rintro _ _ ⟨i,I,x,y,X,Y,rfl⟩ ⟨t,T,z,w,Z,W,rfl⟩
  have IP := Nat.le_trans (Nat.le_max_left p q) I
  have IQ := Nat.le_trans (Nat.le_max_right p q) I
  have TP := Nat.le_trans (Nat.le_max_left p q) T
  have TQ := Nat.le_trans (Nat.le_max_right p q) T
  have A := P x z (lower_cutoff IP X) (lower_cutoff TP Z)
  have B := Q y w (lower_cutoff IQ Y) (lower_cutoff TQ W)
  exact ⟨CircleCompletion.joinNear A.1 B.1,CircleCompletion.joinNear A.2 B.2⟩

theorem changeSource {F G : Nat → Family} {L : Family}
    (S : ∀ m, Supply (F m)) (A : ∀ m, Agree (G m) (F m)) (H : Converges F L) :
    Converges G L := by
  intro j J
  have J2 := mulPos (positive 1) J
  obtain ⟨d,D⟩ := H _ J2
  exact ⟨d,fun m M => NamedContinuity.join (S m) (NamedContinuity.close_of_agree (A m) J2) (D m M)⟩

private theorem valueReady (p q : Row) (l k m : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (Y0 : Center a b Y) :
    RateGate.Ready (NamedBivariatePolynomial0030.evaluate a b
      (FiniteTaylorJetFTC0230.atPoint (IntegratedTaylorJet0245.rowList p q l k m)) X Y) :=
  NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl (IntegratedTaylorJet0245.rowControl p q l k m C)
      CompletedTaylorCleared0055.dispControl) O C.1 Y0

theorem seam (p q : Row) (l k : Nat) {a b : Value} {X U V W : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (HW : Center a b W)
    (UV : ∃ r, Upper U r ∧ Lower V r)
    (VW : ∃ r, Upper V r ∧ Lower W r) :
    Agree (pair (actual p q l k a b X U V) (actual p q l k a b X V W))
      (actual p q l k a b X U W) ∧
    PlusCuts (actual p q l k a b X U V) (actual p q l k a b X V W)
      (actual p q l k a b X U W) := by
  have UW : ∃ r, Upper U r ∧ Lower W r := by
    obtain ⟨r,UR,VR⟩ := UV
    obtain ⟨t,VT,WT⟩ := VW
    have RT := CutAudit.separated (MetricChart.core HV.1 HV.2.1) VR VT
    exact ⟨r,UR,CutAudit.down (MetricChart.core HW.1 HW.2.1) (SignedOrderCore.weak RT) WT⟩
  obtain ⟨A,AC,AL⟩ := CompletedQuotientMesh0245.complete p q l k O C HU HV UV
  obtain ⟨B,BC,BL⟩ := CompletedQuotientMesh0245.complete p q l k O C HV HW VW
  obtain ⟨D,_,DL⟩ := CompletedQuotientMesh0245.complete p q l k O C HU HW UW
  have F := pairConverges AL BL
  have S (m : Nat) : Supply (pair (increment p q l k m a b X U V) (increment p q l k m a b X V W)) :=
    PiecewiseMesh.supply.mpr ⟨PrimitiveIncrement.supply (valueReady p q l k m O C HV).1
      (valueReady p q l k m O C HU).1,PrimitiveIncrement.supply (valueReady p q l k m O C HW).1
      (valueReady p q l k m O C HV).1⟩
  have E (m : Nat) := (TubeSlope.compose (valueReady p q l k m O C HU)
    (valueReady p q l k m O C HV) (valueReady p q l k m O C HW)).1
  have Q := changeSource S (fun m => ⟨(E m).2,(E m).1⟩) F
  have SP : Supply (pair (actual p q l k a b X U V) (actual p q l k a b X V W)) :=
    PiecewiseMesh.supply.mpr ⟨A,B⟩
  have AG := CofinalCompletedLimitUnique0120.unique
    (fun m => ⟨m,Nat.le_refl _,PrimitiveIncrement.supply (valueReady p q l k m O C HW).1
      (valueReady p q l k m O C HU).1⟩) Q DL
  refine ⟨AG,fun j => ?_⟩
  have R := FixedSorted.both SP D AG j
  have P' := PiecewiseMesh.addition SP (PiecewiseMesh.close AC BC) j
  exact ⟨R.1.symm.trans P'.1,R.2.symm.trans P'.2⟩

#print axioms pairConverges
#print axioms seam
end CoefficientPole.CompletedQuotientMeshSeams0245
