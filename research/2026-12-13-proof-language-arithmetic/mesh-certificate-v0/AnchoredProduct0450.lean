import ScalarODEFlowSimplify0450
import AnchoredRealConstant0450
set_option autoImplicit false
namespace CoefficientPole.AnchoredProduct0450
open CutHost (Point less)
open ModulusZone (Value)
open RealGrid (guess)
open MetricChart (Close)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (secant)
open CalibrationCharacterization (Ready)
open NamedGraph (Agree)
open RealLinear (product)
open PiecewiseMesh (pair)
open ProductPoint0405 (point samples)
open ProductRule0430 (productClose)
open UniformProductRule0440 (primitive)

def At (P : Point → Point) (a b : Value) (T V : Point) : Prop :=
  ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y,
    HeightWindow a b Y → (less T Y ∨ less Y T) → Close m (guess T) (guess Y) →
    Close j (guess V) (secant P T Y)

def derivativePoint (A B C D : Point) : Point :=
  ExponentialProduct0405.addPoint (point C B) (point A D)

theorem target (A B C D : Point) :
    Agree (pair (product (guess C) (guess B)) (product (guess A) (guess D)))
      (guess (derivativePoint A B C D)) := by
  let U := point C B
  let V := point A D
  have UR := RealGrid.ready U
  have VR := RealGrid.ready V
  have L := DirectedWindowCalculus.pair_agree (ProductPoint0405.nameAgree C B)
    (ProductPoint0405.nameAgree A D)
  have U0 := CompletedExpContinuity0415.nameGuess U
  have V0 := CompletedExpContinuity0415.nameGuess V
  have M := DirectedWindowCalculus.pair_agree ⟨U0.2,U0.1⟩ ⟨V0.2,V0.1⟩
  have N := NamedGraph.trans (CutHost.name_exact (ExponentialProduct0405.addPoint U V)).1
    (ExponentialProduct0405.sumRead U V)
    (CompletedExpContinuity0415.nameGuess (ExponentialProduct0405.addPoint U V))
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨UR.1,VR.1⟩) L
    (NamedGraph.trans (ExponentialProduct0405.sumReady U V).1 M N)

private theorem recode (P Q : Point → Point) {X Y : Point}
    (O : less X Y ∨ less Y X) :
    Agree (secant (primitive P Q) X Y)
      (SignedQuotient.rate (guess X) (samples (P X) (Q X)) (guess Y) (samples (P Y) (Q Y))) := by
  have RX := RealGrid.ready X
  have RY := RealGrid.ready Y
  have RA := ProductPoint0405.ready (P X) (Q X)
  have RB := ProductPoint0405.ready (P Y) (Q Y)
  have SH := O.imp WindowRate.wide WindowRate.wide
  have X0 := ProductPoint0405.nameAgree (P X) (Q X)
  have Y0 := ProductPoint0405.nameAgree (P Y) (Q Y)
  exact SignedSecantRecode0415.either RX (RealGrid.ready (primitive P Q X))
    RY (RealGrid.ready (primitive P Q Y)) RX RA RY RB SH
    ⟨RX.2,RX.2⟩ ⟨X0.2,X0.1⟩ ⟨RY.2,RY.2⟩ ⟨Y0.2,Y0.1⟩

/-- Ordinary anchored product rule at a completed center, preserving
    its actual product name. Only center-specific moduli are used. -/
theorem atPoint {P Q : Point → Point} {a b : Value} {T V W : Point}
    (P0 : At P a b T V) (Q0 : At Q a b T W)
    (QC : ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, HeightWindow a b Y →
      Close m (guess T) (guess Y) → Close j (guess (Q Y)) (guess (Q T))) :
    At (primitive P Q) a b T (derivativePoint (P T) (Q T) V W) := by
  intro j J
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
  have J8 : 0<2*(2*(2*j)) := Int.mul_pos (by decide) J4
  have J16 : 0<2*(2*(2*(2*j))) := Int.mul_pos (by decide) J8
  have RV := RealGrid.ready V
  have RW := RealGrid.ready W
  have RP := RealGrid.ready (P T)
  have RQ := RealGrid.ready (Q T)
  obtain ⟨k,K,L⟩ := productClose RV RQ J16
  obtain ⟨h,I,R⟩ := productClose RP RW J16
  obtain ⟨m,M,F⟩ := P0 k K
  obtain ⟨n,N,G⟩ := Q0 h I
  obtain ⟨v,V0,C⟩ := QC k K
  let r := max m (max n v)
  refine ⟨r,Int.lt_of_lt_of_le M (Int.le_max_left ..),fun Y HY O H => ?_⟩
  have PF := NamedContinuity.reverse (F Y HY O (NamedContinuity.clip M (Int.le_max_left ..) H))
  have QF := NamedContinuity.reverse (G Y HY O
    (NamedContinuity.clip N (Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)) H))
  have CV := C Y HY (NamedContinuity.clip V0 (Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)) H)
  have S := O.imp WindowRate.wide WindowRate.wide
  have RT := RealGrid.ready T
  have RY := RealGrid.ready Y
  have PY := RealGrid.ready (P Y)
  have QY := RealGrid.ready (Q Y)
  have Psec := ProductSecant0430.readyRate RT RP RY PY S
  have Qsec := ProductSecant0430.readyRate RT RQ RY QY S
  have A0 := CompletedLogProductTransfer0405.pairClose (L _ _ PF CV)
    (R _ _ (NamedContinuity.close_of_agree ⟨RP.2,RP.2⟩ I) QF)
  have C0 := ProductSecant0430.agrees RT RY RP PY RQ QY S
  have L0 := PiecewiseMesh.supply.mpr ⟨RealLinear.supply (RealLinear.center _ _) Psec.1 QY.1,
    RealLinear.supply (RealLinear.center _ _) RP.1 Qsec.1⟩
  have L1 := PiecewiseMesh.supply.mpr ⟨RealLinear.supply (RealLinear.center _ _) RV.1 RQ.1,
    RealLinear.supply (RealLinear.center _ _) RP.1 RW.1⟩
  have K0 := NamedContinuity.join L0 (NamedContinuity.close_of_agree C0 J8) A0
  have K1 := NamedContinuity.join L1 K0
    (NamedContinuity.close_of_agree (target (P T) (Q T) V W) J4)
  have PR := ProductSecant0430.readyRate RT (ProductPoint0405.ready (P T) (Q T))
    RY (ProductPoint0405.ready (P Y) (Q Y)) S
  exact NamedContinuity.reverse (NamedContinuity.join PR.1
    (NamedContinuity.close_of_agree (recode P Q O) J2) K1)

#print axioms target
#print axioms atPoint
end CoefficientPole.AnchoredProduct0450
