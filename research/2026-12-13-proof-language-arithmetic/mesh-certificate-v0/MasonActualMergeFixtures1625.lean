import MasonActualMergeAdapter1625
import MasonOuterWeightedActual1620
set_option autoImplicit false
namespace CoefficientPole.MasonActualMergeAdapter
open MasonCompactReport (compute)
open MasonSignedContentReadout (signed)
open IntegerRowArithmetic (product)

private abbrev p : List Int := [2,2,-2,-2]
private abbrev q : List Int := [-12,0,9,3]

/-- Both inputs are nonmonic and contribute two tagged rows. One factor
    overlaps across inputs, and the added exponent collides with two
    disjoint rows at the same exponent. -/
theorem double_scaled_partial_overlap :
    (compute p).map (fun O=>O.entries) = some [(1,[-1,1]),(2,[1,1])] ∧
    (compute q).map (fun O=>O.entries) = some [(1,[-1,1]),(2,[2,1])] ∧
    (compute (product p q)).map (fun O=>O.entries)=some [(2,[-2,-1,2,1])] ∧
    signed (product p q)= -6 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms double_scaled_partial_overlap
end CoefficientPole.MasonActualMergeAdapter
