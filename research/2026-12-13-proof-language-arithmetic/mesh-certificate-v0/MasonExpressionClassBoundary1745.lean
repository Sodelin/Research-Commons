import MasonExpressionSubstitution1745
set_option autoImplicit false
namespace CoefficientPole.MasonExpressionClassBoundary
open MasonExpressionNF (Expr dnf eval)
open MasonClauseAntichain (pruneD)
open MasonClauseClasses (DMatch DSupport)
open MasonFiniteLattice (EqCoeff)
open MasonFiniteDistributivity (gcdf)

def factored : Expr := .join (.atom [0,1]) (.atom [1,1])
def atomized : Expr := .atom [0,1,1]

theorem raw_same : eval factored=eval atomized := rfl
theorem factored_output : pruneD (dnf factored) = [ [[0,1]], [[1,1]] ] := rfl
theorem atomized_output : pruneD (dnf atomized)=[[[0,1,1]]] := rfl

/-- Exact final coefficient equality is strictly weaker than equality of
    retained value classes; the tiny factored and atomized trees show why
    the normalization theorem cannot quantify arbitrary semantic rewrites. -/
theorem class_boundary : ¬ DSupport (pruneD (dnf factored)) (pruneD (dnf atomized)) := by
  intro H
  rw [factored_output,atomized_output] at H
  obtain ⟨b,M,E⟩ := H [[0,1]] (.head _)
  cases M with
  | head =>
    have D := E 2
    change (0:Int)=1 at D
    cases D
  | tail _ H => cases H

#print axioms raw_same
#print axioms class_boundary
end CoefficientPole.MasonExpressionClassBoundary
