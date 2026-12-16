import AnchoredProduct0450
import ExpUniformStocks0440
set_option autoImplicit false
namespace CoefficientPole.AnchoredODEUniqueness0450
open CutHost (Point rat less)
open ModulusZone (Value)
open CutAudit (lt)
open MovingWindow (atom)
open ExpUniform0420 (HeightWindow)
open CompletedDeductiveExp0400 (exp)
open ExpReflectedDerivative0435 (reflect reflectedExp)
open AnchoredProduct0450 (At derivativePoint)
open ProductPoint0405 (point)
open ODEUniformUniqueness0440 (pointComm)

theorem factorAt {a b : Value} {T : Point} (HT : HeightWindow a b T) :
    At reflectedExp a b T (reflect (reflectedExp T)) := by
  intro j J
  obtain ⟨m,M,D⟩ := ExpReflectedDerivative0435.uniform a b j J
  have TT := RealGrid.ready T
  have X := NamedContinuity.close_of_agree (show NamedGraph.Agree (RealGrid.guess T) (RealGrid.guess T)
    from ⟨TT.2,TT.2⟩) M
  refine ⟨m,M,fun Y HY O C => ?_⟩
  rcases O with F|R
  · exact D T T Y _ HT HT HY F rfl X C
  · exact SignedQuotient.change_side.mp (D T Y T _ HT HY HT R rfl C X)

theorem normalizedFlat {F : Point → Point} {a b : Value}
    (D : ∀ T, HeightWindow a b T → At F a b T (F T)) :
    AnchoredFlat0450.AnchoredZero (fun T => point (reflectedExp T) (F T)) a b := by
  intro T HT
  have QC : ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, HeightWindow a b Y →
      MetricChart.Close m (RealGrid.guess T) (RealGrid.guess Y) →
      MetricChart.Close j (RealGrid.guess (reflectedExp Y)) (RealGrid.guess (reflectedExp T)) := by
    intro j J
    obtain ⟨m,M,H⟩ := ExpUniformStocks0440.metricReflected a b j J
    exact ⟨m,M,fun Y HY C => NamedContinuity.reverse (H T Y HT HY C)⟩
  have I := AnchoredProduct0450.atPoint (D T HT) (factorAt HT) QC
  have Z : derivativePoint (F T) (reflectedExp T) (F T) (reflect (reflectedExp T))
      = AnchoredFlat0450.z := ODEUniformUniqueness0440.sumProductZero _ _
  rw [Z] at I
  have C : UniformProductRule0440.primitive F reflectedExp = (fun T => point (reflectedExp T) (F T)) :=
    funext fun t => pointComm _ _
  rw [C] at I
  exact I

/-- Ordinary anchored derivative y'=y on a bounded interval; no uniform
    derivative radius, range bound or continuity premise. -/
theorem uniqueWithBar {F : Point → Point} {a b : Value} {T : Point}
    (AB : lt a b) (Bar : GaugeBar.Bar a b)
    (D : ∀ X, HeightWindow a b X → At F a b X (F X))
    (H0 : HeightWindow a b (rat (atom 0))) (HT : HeightWindow a b T)
    (I : CutHost.Same (F (rat (atom 0))) (rat (atom 1))) : F T = exp T := by
  let E := exp T
  let G := reflectedExp T
  have P := CompletedExpCut0400.positive T
  obtain ⟨c,d,PA,CD,_,_,L,U,_,_,_,_⟩ := ProductChart0405.chart P P P
  have PB := ReciprocalOrder0330.pointPositive PA (Int.le_of_lt CD)
  have N : G = ReciprocalCutPoint0350.point PA PB L U :=
    CutHost.extensional _ _ (ExponentialNegation0410.expNeg T PA PB L U)
  have INV : point E G = rat (atom 1) := by
    rw [N]
    exact CutHost.extensional _ _ (ProductReciprocal0405.inverse PA PB L U)
  have K := AnchoredRealConstant0450.constantOn AB Bar (normalizedFlat D) HT H0
  change point G (F T) = point (reflectedExp (rat (atom 0))) (F (rat (atom 0))) at K
  have Z0 : reflectedExp (rat (atom 0)) = rat (atom 1) := by
    unfold reflectedExp reflect
    rw [NormalizedExponentialIVP0435.subZero]
    exact CutHost.extensional _ _ ExponentialIVP0425.atZero
  rw [Z0,CutHost.extensional _ _ I,IntegratingFactor0435.oneLeft] at K
  calc
    F T = point (rat (atom 1)) (F T) := (IntegratingFactor0435.oneLeft _).symm
    _ = point (point E G) (F T) := congrArg (fun p => point p (F T)) INV.symm
    _ = point E (point G (F T)) := IntegratingFactor0435.associate _ _ _
    _ = E := by rw [K,NormalizedExponentialIVP0435.oneRight]

#print axioms normalizedFlat
#print axioms uniqueWithBar
end CoefficientPole.AnchoredODEUniqueness0450
