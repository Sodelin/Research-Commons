import ScalarODEComplete0450
set_option autoImplicit false
namespace CoefficientPole.ScalarODEFlowSimplify0450
open CutHost (Point sub name)
open RealGrid (guess)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open ProductPoint0405 (point samples)
open ScalarExpODE0445 (phase solution)
open CalibrationCharacterization (Ready)

private theorem subtractRead (A B : Point) :
    Agree (difference (guess B) (guess A)) (guess (sub B A)) := by
  have AB := CompletedExpContinuity0415.nameGuess A
  have BB := CompletedExpContinuity0415.nameGuess B
  have D := PrimitiveIncrement.congr (show Agree (guess B) (name B) from ⟨BB.2,BB.1⟩)
    (show Agree (guess A) (name A) from ⟨AB.2,AB.1⟩)
  have N := PrimitiveIncrement.supply (CutHost.name_exact B).1 (CutHost.name_exact A).1
  exact NamedGraph.trans N D
    (NamedGraph.trans (CutHost.name_exact (sub B A)).1
      (ExponentialQuotient0410.heightDifference B A) (CompletedExpContinuity0415.nameGuess (sub B A)))

theorem phaseSub (K A B : Point) : sub (phase K B) (phase K A) = phase K (sub B A) := by
  have RK := RealGrid.ready K
  have DA := RealGrid.ready A
  have DB := RealGrid.ready B
  have DS : Ready (difference (guess B) (guess A)) :=
    ⟨PrimitiveIncrement.supply DB.1 DA.1,PrimitiveIncrement.below DB.2 DA.2⟩
  have R := IntegratingFactor0435.productReady RK DS
  have L := subtractRead (phase K A) (phase K B)
  have E := ScalarExpODE0445.phaseDifference K A B
  have Q := IntegratingFactor0435.productCongr RK DS RK (RealGrid.ready (sub B A))
    ⟨RK.2,RK.2⟩ (subtractRead A B)
  apply IntegratingFactor0435.eqOfAgree
  exact NamedGraph.trans (PrimitiveIncrement.supply
    (RealGrid.supply (phase K B)) (RealGrid.supply (phase K A))) ⟨L.2,L.1⟩
    (NamedGraph.trans R.1 E (NamedGraph.trans (ProductPoint0405.ready K (sub B A)).1 Q
      (ProductPoint0405.nameAgree K (sub B A))))

/-- The evolution from X to Y depends only on the actual completed
    signed displacement Y-X, for every completed coefficient. -/
theorem trajectory {K : Point} {F : Point → Point} (D : ScalarODEComplete0450.Solves K F) (X Y : Point) :
    F Y = point (solution K (sub Y X)) (F X) := by
  rw [ScalarODEComplete0450.trajectory D X Y,phaseSub]
  rfl

#print axioms phaseSub
#print axioms trajectory
end CoefficientPole.ScalarODEFlowSimplify0450
