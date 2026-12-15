import MasonExternalWitnessUnique1555
set_option autoImplicit false
namespace CoefficientPole.MasonExternalVerifierClean
open StockSparseBasis (Entry)
open MasonExternalSpan (span)

def accepts (es : List Entry) : Bool := (extract 1 (span 1 es) es).isSome

theorem fixture_holes : accepts [(2,[0,1]),(4,[1,1])]=true := by rfl
theorem fixture_empty : accepts []=true := by rfl
theorem fixture_dup : accepts [(2,[0,1]),(2,[1,1])]=false := by rfl
theorem fixture_reversed : accepts [(4,[0,1]),(2,[1,1])]=false := by rfl
theorem fixture_constant : accepts [(2,[7])]=false := by rfl
theorem fixture_zero_tag : accepts [(0,[1,1])]=false := by rfl

#print axioms fixture_holes
#print axioms fixture_empty
#print axioms fixture_dup
#print axioms fixture_reversed
#print axioms fixture_constant
#print axioms fixture_zero_tag
end CoefficientPole.MasonExternalVerifierClean
