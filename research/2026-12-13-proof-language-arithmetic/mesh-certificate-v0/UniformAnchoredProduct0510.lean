import AnchoredScalarODE0500
import UniformAnchoredRealConstant0505
import UniformStockManagement0440
import ScalarODEFlowSimplify0450
import AnchoredRealConstant0450
set_option autoImplicit false
namespace CoefficientPole.UniformAnchoredProduct0510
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

open AnchoredProduct0450 (derivativePoint target)
open UniformProductRule0440 (OnBound GraphBound UniformContinuous productMod productMod_pos)
open RealTagTree0420 (Graph)

/-- One cutoff per precision, for an arbitrary completed anchor T and
    one independently moving completed endpoint Y. -/
def UniformAt (G : Graph) (P : Point → Point) (a b : Value) : Prop :=
  ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ T Y V,
    HeightWindow a b T → HeightWindow a b Y → G T V →
    (less T Y ∨ less Y T) → Close m (guess T) (guess Y) →
    Close j (guess V) (secant P T Y)

theorem fromTwoEndpoints {G : Graph} {P : Point → Point} {a b : Value}
    (D : GenericUniformFTC0430.UniformDerivative G P a b) : UniformAt G P a b := by
  intro j J
  obtain ⟨m,M,H⟩ := D j J
  refine ⟨m,M,fun T Y V HT HY G0 O C => ?_⟩
  have TT := (RealGrid.ready T).2
  have R := NamedContinuity.close_of_agree (show Agree (guess T) (guess T) from ⟨TT,TT⟩) M
  exact O.elim (fun L => H T T Y V HT HT HY L G0 R C)
    (fun Q => SignedQuotient.change_side.mp (H T Y T V HT HY HT Q G0 C R))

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

/-- Uniform anchored product rule. The left factor is at the fixed
    center in the second term, so only the right factor needs an
    independent uniform continuity argument. -/
theorem uniform {G H : Graph} {P Q : Point → Point} {a b : Value} {M : Int}
    (MP : 0<M) (P0 : OnBound M P a b) (Q0 : OnBound M Q a b)
    (GV : GraphBound M G a b) (HV : GraphBound M H a b)
    (DP : UniformAt G P a b) (DQ : UniformAt H Q a b)
    (QC : UniformContinuous Q a b) :
    UniformAt (UniformProductRule0440.graph G H P Q) (primitive P Q) a b := by
  intro j J
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
  have J8 : 0<2*(2*(2*j)) := Int.mul_pos (by decide) J4
  have J16 : 0<2*(2*(2*(2*j))) := Int.mul_pos (by decide) J8
  let k := productMod M M (2*(2*(2*(2*j))))
  have K := productMod_pos MP MP J16
  obtain ⟨m,MM,F⟩ := DP k K
  obtain ⟨n,N,G0⟩ := DQ k K
  obtain ⟨r,R,C⟩ := QC k K
  let s := max m (max n r)
  have MS : m≤s := Int.le_max_left ..
  have NS : n≤s := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have RS : r≤s := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  refine ⟨s,Int.lt_of_lt_of_le MM MS,fun T Y Z HT HY ⟨V,W,V0,W0,Z0⟩ O D => ?_⟩
  subst Z
  have RV := RealGrid.ready V
  have RW := RealGrid.ready W
  have RP := RealGrid.ready (P T)
  have RQ := RealGrid.ready (Q T)
  have PF := NamedContinuity.reverse (F T Y V HT HY V0 O (NamedContinuity.clip MM MS D))
  have QF := NamedContinuity.reverse (G0 T Y W HT HY W0 O (NamedContinuity.clip N NS D))
  have CV := NamedContinuity.reverse (C T Y HT HY (NamedContinuity.clip R RS D))
  have L := UniformProductRule0440.productClose MP MP J16 (GV T V HT V0) (Q0 T HT)
  have R0 := UniformProductRule0440.productClose MP MP J16 (P0 T HT) (HV T W HT W0)
  have S := O.imp WindowRate.wide WindowRate.wide
  have RT := RealGrid.ready T
  have RY := RealGrid.ready Y
  have PY := RealGrid.ready (P Y)
  have QY := RealGrid.ready (Q Y)
  have Psec := ProductSecant0430.readyRate RT RP RY PY S
  have Qsec := ProductSecant0430.readyRate RT RQ RY QY S
  have A0 := CompletedLogProductTransfer0405.pairClose (L _ _ PF CV)
    (R0 _ _ (NamedContinuity.close_of_agree ⟨RP.2,RP.2⟩ K) QF)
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

#print axioms fromTwoEndpoints
#print axioms uniform
end CoefficientPole.UniformAnchoredProduct0510
