import MasonFiniteSeparatorMinimum1815
set_option autoImplicit false
namespace CoefficientPole.MasonGreedyMinimumBoundary
open MasonExpressionNF (Expr)
open MasonCoefficientBooleanBridge (coeffModel)
open MasonDeletionSeparator (slim)
open MasonFiniteSeparatorMinimum (compactMinimum)
open MasonSeparatorVerifier (Payload)

def source : Expr := .join (.atom [5]) (.meet (.atom [2]) (.atom [3]))
def sink : Expr := .bottom
def given : Payload := (true,[[5],[2],[3]])

/-- Greedy deletion is correct but can keep strictly more classes than
    a minimum inside the same pool. The first class [5] alone works,
    but deleting that class first keeps a different feasible pair. -/
theorem greedy_not_minimum :
    (slim coeffModel source sink given).rows=[[2],[3]] ∧
    (compactMinimum coeffModel source sink given rfl).rows=[[5]] :=
  ⟨rfl,rfl⟩

#print axioms greedy_not_minimum
end CoefficientPole.MasonGreedyMinimumBoundary
