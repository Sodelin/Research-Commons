import CompletedPointApart0415
set_option autoImplicit false
namespace CoefficientPole.ExponentialIVP0425
open CutHost (Point rat Same)
open MovingWindow (atom)
open MetricChart (Close)
open RealGrid (guess)
open CompletedDeductiveExp0400 (exp)

def secant (P : Point → Point) (A B : Point) : RelationalTail.Family :=
  SignedQuotient.rate (guess A) (guess (P A)) (guess B) (guess (P B))

/-- A global IVP specification for y'=y, y(0)=1, in terms of
    two unrelated endpoints and their metric apartness. -/
def Solves (P : Point → Point) : Prop :=
  Same (P (rat (atom 0))) (rat (atom 1)) ∧
    ∀ T : Point, ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ A B : Point,
      SignedQuotient.Apart (guess A) (guess B) →
      Close m (guess T) (guess A) → Close m (guess T) (guess B) →
      Close e (guess (P T)) (secant P A B)

theorem atZero : Same (exp (rat (atom 0))) (rat (atom 1)) := by
  have H := CompletedExpRational0400.agrees (atom 0)
  have E : SignedRationalExp0350.exp (atom 0) = rat (atom 1) := by
    unfold SignedRationalExp0350.exp
    rw [dif_neg (by decide),dif_neg (by decide)]
  exact E ▸ H

theorem exponential : Solves exp :=
  ⟨atZero,CompletedPointApart0415.expDerivative⟩

theorem existsSolution : ∃ P : Point → Point, Solves P := ⟨exp,exponential⟩

#print axioms atZero
#print axioms existsSolution
end CoefficientPole.ExponentialIVP0425
