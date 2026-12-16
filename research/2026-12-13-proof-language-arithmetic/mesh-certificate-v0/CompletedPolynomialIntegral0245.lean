import ParametricMesh0230
import FiniteTaylorJetFTC0230
set_option autoImplicit false
namespace CoefficientPole.CompletedPolynomialIntegral0245
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Upper Lower)
open NamedGraph (Agree)
open NamedContinuity (Center)
open ControlledQuotientJets0050 (ListControl)
open FiniteTaylorJetFTC0230 (graph atPoint primeRead)
open WindowSlope (le)
open ParametricMesh0230 (jointRead target)

/-- Integrate the derivative of a supplied parametric Horner primitive.
    The completed center is shared inside each rational mesh, but the
    represented primitive endpoints are independently read. -/
theorem integral (F : Value → List Value) {a b : Value} {X U V : Family}
    (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (L : ListControl a b (fun x _ => F x))
    (S : ∃ r, Upper U r ∧ Lower V r) :
    Supply (jointRead (graph F) a b X U V) ∧ Cauchy (jointRead (graph F) a b X U V) ∧
      Agree (jointRead (graph F) a b X U V) (target (atPoint F) a b X U V) := by
  have A := NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl L CompletedTaylorCleared0055.dispControl) O HX HU
  have B := NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl L CompletedTaylorCleared0055.dispControl) O HX HV
  have H : ParametricMesh0230.Uniform (graph F) (atPoint F) a b := by
    intro j J
    obtain ⟨e,Q,W⟩ := FiniteTaylorJetFTC0230.uniform L j J
    exact ⟨e,Q,fun i I x u v w XW UW VW R => W i I x XW u v w UW.1 VW.2 R⟩
  have D : ∀ x, RationalDensity.Dense (graph F x) a b := by
    intro x t lo hi TL TR TT TH
    exact ⟨t,primeRead F x t,TL,TR,TT,TH,rfl⟩
  exact ⟨ParametricMesh0230.supply _ O HX HU HV D S,
    ParametricMesh0230.complete (graph F) (atPoint F) H (PrimitiveIncrement.supply B.1 A.1)
      (PrimitiveIncrement.below B.2 A.2)⟩

#print axioms integral
end CoefficientPole.CompletedPolynomialIntegral0245
