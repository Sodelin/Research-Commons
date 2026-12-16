import ExemplarRegularity0512
set_option autoImplicit false
namespace CoefficientPole.ScalarShiftExemplar0512
open CutHost (Point sub)
open NamedGraph (Agree)
open RealGrid (guess)
open ScalarExpODE0445 (phase)
open ProductPoint0405 (point)
open CompletedDeductiveExp0400 (exp)
open PrimitiveIncrement (difference)
open RealLinear (product)
open ExpUniform0420 (HeightWindow)
open ModulusZone (Value)

/-- A named difference uses separate readouts for each operand but
    denotes the same point as completed subtraction. -/
theorem diffGuess (A B : Point) : Agree (difference (guess A) (guess B)) (guess (sub A B)) := by
  have X := CompletedExpContinuity0415.nameGuess A
  have Y := CompletedExpContinuity0415.nameGuess B
  have H := PrimitiveIncrement.congr ⟨X.2,X.1⟩ ⟨Y.2,Y.1⟩
  exact NamedGraph.trans (PrimitiveIncrement.supply (CutHost.name_exact A).1 (CutHost.name_exact B).1) H
    (NamedGraph.trans (CutHost.name_exact (sub A B)).1 (ExponentialQuotient0410.heightDifference A B)
      (CompletedExpContinuity0415.nameGuess (sub A B)))

/-- Distributing the completed coefficient over the actual independent
    endpoint difference yields equality of represented points. -/
theorem phaseDisplacement (K X Y : Point) :
    sub (phase K Y) (phase K X) = point K (sub Y X) := by
  have K0 := RealGrid.ready K
  have D := diffGuess Y X
  have A := diffGuess (phase K Y) (phase K X)
  have RY := RealGrid.ready Y
  have RX := RealGrid.ready X
  have R : RateGate.Ready (difference (guess Y) (guess X)) :=
    ⟨PrimitiveIncrement.supply RY.1 RX.1,PrimitiveIncrement.below RY.2 RX.2⟩
  have C := IntegratingFactor0435.productCongr K0 R K0 (RealGrid.ready (sub Y X))
    ⟨K0.2,K0.2⟩ D
  have U := IntegratingFactor0435.productReady K0 R
  have V := ProductPoint0405.ready K (sub Y X)
  have E := ScalarExpODE0445.phaseDifference K X Y
  exact IntegratingFactor0435.eqOfAgree
    (NamedGraph.trans (PrimitiveIncrement.supply (RealGrid.supply (phase K Y))
      (RealGrid.supply (phase K X))) ⟨A.2,A.1⟩
      (NamedGraph.trans U.1 E (NamedGraph.trans V.1 C (ProductPoint0405.nameAgree K (sub Y X)))))

theorem anchoredFlowWithBar {K X Y : Point} {F : Point → Point} {a b : Value}
    (AB : CutAudit.lt a b) (B : GaugeBar.Bar a b)
    (D : AnchoredScalarODE0500.SolvesOn K F a b)
    (HX : HeightWindow a b X) (HY : HeightWindow a b Y) :
    F Y = point (exp (point K (sub Y X))) (F X) := by
  rw [AnchoredScalarODEConstructive0500.flow AB B D HX HY,phaseDisplacement]

#print axioms diffGuess
#print axioms phaseDisplacement
#print axioms anchoredFlowWithBar
end CoefficientPole.ScalarShiftExemplar0512
