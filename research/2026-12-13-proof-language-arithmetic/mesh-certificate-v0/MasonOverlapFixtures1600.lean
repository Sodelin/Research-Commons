import MasonSharedProduct1600
set_option autoImplicit false
namespace CoefficientPole.MasonSharedProduct
open IntegerRowArithmetic (product)
open StockPolynomialPacking (Bezout)

private abbrev p : List Int := [-1,-1,1,1]
private abbrev q : List Int := [-1,1]

/-- A partially shared factor changes multiplicity; its new exponent can
    collide with a disjoint factor, requiring grouping into one slot. -/
theorem partial_collision :
    (MasonCompactReport.compute p).map (fun R=>R.entries)=some [(1,[-1,1]),(2,[1,1])] ∧
    (MasonCompactReport.compute q).map (fun R=>R.entries)=some [(1,[-1,1])] ∧
    (MasonCompactReport.compute (product p q)).map (fun R=>R.entries)=some [(2,[-1,0,1])] := by
  exact ⟨rfl,rfl,rfl⟩

theorem partial_blocks_cross : ¬Nonempty (Bezout p q) := no_cross_at_root 1 rfl rfl

/-- The same two factors can occur in different tag-order in the two
    inputs. The raw product still merges both into the correct slot. -/
theorem crossed_tag_order :
    (MasonCompactReport.compute [1,-1,-1,1]).map (fun R=>R.entries)
      =some [(1,[1,1]),(2,[-1,1])] ∧
    (MasonCompactReport.compute (product [1,-1,-1,1] p)).map (fun R=>R.entries)
      =some [(3,[-1,0,1])] := by
  exact ⟨rfl,rfl⟩

#print axioms partial_collision
#print axioms partial_blocks_cross
#print axioms crossed_tag_order
end CoefficientPole.MasonSharedProduct
