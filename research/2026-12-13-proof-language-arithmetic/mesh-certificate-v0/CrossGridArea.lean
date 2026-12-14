import Lean
set_option autoImplicit false
namespace CrossGridArea

-- No completed disk area is an input. Readouts share a measurement stock.
-- Sharper directed errors: only the opposite mesh's area gap and
-- this mesh's upper perimeter excess appear in an upper comparison.
theorem sharp (I O J Q L U M V : Int)
    (cross : I ≤ Q ∧ J ≤ O)
    (a : I ≤ L ∧ L ≤ U) (b : J ≤ M ∧ M ≤ V) :
    -((O-I)+(V-J)) ≤ L-V ∧ U-M ≤ (Q-J)+(U-I) := by
  obtain ⟨c,d⟩ := cross
  obtain ⟨e,f⟩ := a
  obtain ⟨g,h⟩ := b
  exact ⟨by omega, by omega⟩

-- Relate an area reading on one grid to a perimeter reading on the other.
theorem area_perimeter (I O J Q L U : Int)
    (cross : I ≤ Q ∧ J ≤ O) (a : I ≤ L ∧ L ≤ U) :
    -(Q-J)-(U-I) ≤ J-U ∧ J-L ≤ O-I := by
  obtain ⟨c,d⟩ := cross
  obtain ⟨e,f⟩ := a
  exact ⟨by omega, by omega⟩

-- Gap control by itself gives no comparison, even with zero gaps.
theorem zero_gaps_not_enough :
    ∃ I O J Q : Int, I = O ∧ J = Q ∧ ¬(I ≤ Q ∧ J ≤ O) :=
  ⟨0, 0, 1, 1, by decide⟩

#print axioms sharp
#print axioms area_perimeter
#print axioms zero_gaps_not_enough
end CrossGridArea
