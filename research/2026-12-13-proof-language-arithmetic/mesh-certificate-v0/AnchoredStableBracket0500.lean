import AnchoredFlat0450
set_option autoImplicit false
namespace CoefficientPole.AnchoredStableBracket0500
open CutHost (Point less)
theorem squashCases {A T B : Point} (noL : ¬ less T A) (noR : ¬ less B T) :
    ¬ ¬ (A = T ∨ T = B ∨ (less A T ∧ less T B)) := by
  intro deny
  have nL : ¬ less A T := by
    intro L
    have nR : ¬ less T B := fun R => deny (.inr (.inr ⟨L,R⟩))
    exact deny (.inr (.inl (CutHost.extensional _ _ (CutHost.tight nR noR))))
  exact deny (.inl (CutHost.extensional _ _ (CutHost.tight nL noL)))
theorem bracketTest {P : Point → Point} {A T B : Point} {e : Int} (E : 0 < e)
    (AB : less A B) (noL : ¬ less T A) (noR : ¬ less B T)
    (L : less A T → MetricChart.Close e (RealGrid.guess AnchoredFlat0450.z)
      (GenericUniformFTC0430.secant P T A))
    (R : less T B → MetricChart.Close e (RealGrid.guess AnchoredFlat0450.z)
      (GenericUniformFTC0430.secant P T B))
    {Q : Prop} (stable : ¬ ¬ Q → Q)
    (consume : AnchoredFlat0450.Certified P E A B → Q) : Q :=
  stable (fun n => squashCases noL noR (fun h =>
    n (consume (AnchoredFlat0450.bracket E AB h L R))))
#print axioms squashCases
#print axioms bracketTest
end CoefficientPole.AnchoredStableBracket0500
