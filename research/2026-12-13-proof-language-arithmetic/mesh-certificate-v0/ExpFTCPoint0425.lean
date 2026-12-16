import CompletedMeshIntegral0425
import ExponentialQuotient0410
set_option autoImplicit false
namespace CoefficientPole.ExpFTCPoint0425
open CutHost (Point less sub name)
open ModulusZone (Value)
open NamedGraph (Agree)
open RealGrid (guess)
open CoefficientPole.CompletedExpCut0400 (exp)
open ExpUniform0420 (HeightWindow)
open CompletedMeshIntegral0425 (expIntegralName)
open RealMeshReverse0420 (increment)

private theorem bounded {X Y : Point} (XY : less X Y) :
    ∃ l u : Value, HeightWindow l u X ∧ HeightWindow l u Y := by
  obtain ⟨l,L⟩ := X.left
  obtain ⟨u,U⟩ := Y.right
  have A := CutHost.left.mpr L
  have B := CutHost.right.mpr U
  exact ⟨l,u,⟨CutHost.asymm A,fun UH => CutHost.asymm B (CutHost.trans UH XY)⟩,
    ⟨fun YL => CutHost.asymm A (CutHost.trans XY YL),CutHost.asymm B⟩⟩

theorem ready {X Y : Point} (XY : less X Y) :
    RateGate.Ready (expIntegralName X Y) ∧ Agree (expIntegralName X Y) (increment exp X Y) := by
  obtain ⟨l,u,A,B⟩ := bounded XY
  exact CompletedMeshIntegral0425.exponential A B XY

/-- The completed real returned by intrinsic real-tagged integration,
    with no artificial ambient chart argument. -/
def integral {X Y : Point} (XY : less X Y) : Point :=
  let P := (ready XY).1
  CutHost.value (CutShape.cut P.1 P.2)

theorem actual {X Y : Point} (XY : less X Y) :
    CutHost.Same (integral XY) (sub (exp Y) (exp X)) := by
  have RX := CutHost.name_exact (exp X)
  have RY := CutHost.name_exact (exp Y)
  have GX := RealGrid.ready (exp X)
  have GY := RealGrid.ready (exp Y)
  have XG := CompletedExpContinuity0415.nameGuess (exp X)
  have YG := CompletedExpContinuity0415.nameGuess (exp Y)
  have D := PrimitiveIncrement.congr (show Agree (guess (exp Y)) (name (exp Y)) from ⟨YG.2,YG.1⟩)
    (show Agree (guess (exp X)) (name (exp X)) from ⟨XG.2,XG.1⟩)
  have S := ExponentialQuotient0410.heightDifference (exp Y) (exp X)
  have E := NamedGraph.trans (PrimitiveIncrement.supply RY.1 RX.1) D S
  have W := NamedGraph.trans (PrimitiveIncrement.supply GY.1 GX.1) (ready XY).2 E
  have A := CutHost.name_exact (integral XY)
  have B := CutHost.name_exact (sub (exp Y) (exp X))
  have N := (RelationalTail.same_iff A.1 (ready XY).1.1 A.2.1 (ready XY).1.2).mpr
    (fun p => (A.2.2 p).1)
  have C := NamedGraph.trans (ready XY).1.1 N W
  intro p
  have V := FixedSorted.both A.1 B.1 C p
  exact ⟨((A.2.2 p).1.symm.trans V.1).trans (B.2.2 p).1,
    ((A.2.2 p).2.symm.trans V.2).trans (B.2.2 p).2⟩

#print axioms ready
#print axioms actual
end CoefficientPole.ExpFTCPoint0425
