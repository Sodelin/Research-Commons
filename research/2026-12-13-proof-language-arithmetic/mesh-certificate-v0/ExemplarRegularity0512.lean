import UniformAnchoredScalar0510
import AnchoredScalarODEConstructive0500
set_option autoImplicit false
namespace CoefficientPole.ExemplarRegularity0512
open ModulusZone (Value)
open CutHost (Point)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative secant)
open RealTagTree0420 (Graph)
open ProductPoint0405 (point)

/-- Only equality of the completed output points inside the chart.
    No equality of programs or values outside the chart is needed. -/
def SameOn (a b : Value) (P Q : Point → Point) : Prop :=
  ∀ T, HeightWindow a b T → P T=Q T

/-- For the regularity transfer, labels need only survive in one
    direction: from the target problem to the known exemplar. -/
def LabelsInto (a b : Value) (G H : Graph) : Prop :=
  ∀ T V, HeightWindow a b T → G T V → H T V

/-- A two-endpoint secant test can inspect only the output values at
    its two actual endpoints. Once those are equal inside the chart,
    copy the exemplar's single convergence modulus unchanged. -/
theorem transplant {a b : Value} {P Q : Point → Point} {G H : Graph}
    (E : SameOn a b P Q) (L : LabelsInto a b G H)
    (D : UniformDerivative H Q a b) :
    UniformDerivative G P a b := by
  intro j J
  obtain ⟨m,M,W⟩ := D j J
  refine ⟨m,M,fun T X Y V HT HX HY XY GV TX TY => ?_⟩
  have C := W T X Y V HT HX HY XY (L T V HT GV) TX TY
  unfold secant at C ⊢
  rw [E X HX,E Y HY]
  exact C

/-- Uniqueness within a weak initial-data class and one known strong
    exemplar suffice. No conversion of the weak proof's individual
    local radii into a uniform one is required. The result is a
    relation on values, not a claimed executable search for an exemplar. -/
theorem inheritAt {a b : Value} {X : Point} {P : Point → Point}
    {Weak : (Point → Point) → Prop} {Obs : (Point → Point) → Graph}
    (WP : Weak P)
    (unique : ∀ U V, Weak U → Weak V → U X=V X → SameOn a b U V)
    (compatible : ∀ U V, SameOn a b U V → LabelsInto a b (Obs U) (Obs V))
    (exemplar : ∃ Q, Weak Q ∧ P X=Q X ∧ UniformDerivative (Obs Q) Q a b) :
    UniformDerivative (Obs P) P a b := by
  obtain ⟨Q,WQ,matchAnchor,D⟩ := exemplar
  have E := unique P Q WP WQ matchAnchor
  exact transplant E (compatible P Q E) D

/-- Source-specific specialization: ordinary pointwise anchored scalar
    ODE with a chart bisection bar inherits full uniform two-moving
    endpoint differentiation, even though each anchor originally
    supplied its own radius and no global stock or common radius.
    The bar is explicit and no classical choice is called. -/
theorem scalarPointwiseWithBar {K X : Point} {F : Point → Point} {a b : Value}
    (AB : CutAudit.lt a b) (Bar : GaugeBar.Bar a b)
    (D : AnchoredScalarODE0500.SolvesOn K F a b) (HX : HeightWindow a b X) :
    UniformDerivative (ScalarODEStock0450.law K F) F a b := by
  apply inheritAt (X:=X) (Weak:=(fun U => AnchoredScalarODE0500.SolvesOn K U a b))
    (Obs:=ScalarODEStock0450.law K) D
  · intro U V HU HV I T HT
    exact AnchoredScalarODEConstructive0500.uniqueness AB Bar HU HV HX HT I
  · intro U V E T W HT H
    change W=point K (U T) at H
    exact H.trans (congrArg (point K) (E T HT))
  · obtain ⟨Q,S,I,_⟩ := ScalarODEInitialExists0450.existsUniqueAt K X (F X)
    have SQ := S a b (Int.le_of_lt AB)
    exact ⟨Q,fun T HT => AnchoredScalarODE0500.anchored SQ HT rfl,I.symm,SQ⟩

#print axioms transplant
#print axioms inheritAt
#print axioms scalarPointwiseWithBar
end CoefficientPole.ExemplarRegularity0512
