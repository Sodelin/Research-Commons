import ODEUniformUniqueness0440
import UniformDerivativeContinuity0440
import ExpUniformStocks0440
set_option autoImplicit false
namespace CoefficientPole.ODEStockUniqueness0440
open CutHost (Point rat)
open ModulusZone (Value)
open MovingWindow (atom)
open ExpUniform0420 (HeightWindow)
open CompletedDeductiveExp0400 (exp)
open UniformProductRule0440 (OnBound)
open GenericUniformFTC0430 (UniformDerivative)
open ODEUniformUniqueness0440 (selfGraph)

def Solves (F : Point → Point) (l u : Value) : Prop :=
  CutHost.Same (F (rat (atom 0))) (rat (atom 1)) ∧
    UniformDerivative (selfGraph F) F l u ∧
    ∃ M : Int, 0<M ∧ OnBound M F l u

theorem exponential (l u : Value) : Solves exp l u := by
  refine ⟨ExponentialIVP0425.atZero,?_,ExpUniformStocks0440.exponential l u⟩
  intro j J
  obtain ⟨m,M,H⟩ := ExpSecantUniform0420.uniform l u J
  refine ⟨m,M,fun T A B V LT LA LB AB DV TA TB => ?_⟩
  change V=exp T at DV
  subst V
  exact H T A B LT LA LB (.inl AB) TA TB

theorem unique {F : Point → Point} {l u : Value} {T : Point}
    (S : Solves F l u) (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T) :
    F T = exp T := by
  obtain ⟨I,D,M,MP,B⟩ := S
  have U : UniformProductRule0440.UniformContinuous F l u := by
    intro j J
    exact UniformDerivativeContinuity0440.uniform D (fun T _ => ⟨F T,rfl⟩) (Int.le_of_lt MP)
      (fun T V WT TV => by change V=F T at TV; subst V; exact B T WT) J
  exact ODEUniformUniqueness0440.normalized MP B U D H0 HT I

#print axioms exponential
#print axioms unique
end CoefficientPole.ODEStockUniqueness0440
