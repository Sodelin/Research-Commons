import Std

namespace DifferenceBounds

/-- Parity compression of the doubled row/column lattice. -/
theorem parityCompression (yi yj pi pj b : Int) :
    2*yi-pi - (2*yj-pj) ≤ b ↔ yi-yj ≤ (b+pi-pj)/2 := by
  omega

/-- Two nonempty inclusive intervals are disjoint precisely in one of these orders. -/
theorem inclusiveDisjoint (l r x y : Int) (h₁ : l ≤ r) (h₂ : x ≤ y) :
    (¬ ∃ q : Int, l ≤ q ∧ q ≤ r ∧ x ≤ q ∧ q ≤ y) ↔ r < x ∨ y < l := by
  constructor
  · intro h
    by_cases h₃ : l ≤ x
    · by_cases hx : x ≤ r
      · exact False.elim (h ⟨x, h₃, hx, Int.le_refl _, h₂⟩)
      · exact Or.inl (by omega)
    · by_cases hy : l ≤ y
      · exact False.elim (h ⟨l, Int.le_refl _, h₁, by omega, hy⟩)
      · exact Or.inr (by omega)
  · intro h ⟨q, hl, hr, hx, hy⟩
    rcases h with h | h <;> omega

theorem avoidInterval (q l r : Int) : (¬ (l ≤ q ∧ q ≤ r)) ↔ q < l ∨ r < q := by
  omega

/-- Every realized difference assignment obeys the incremental two-old-segment bound. -/
theorem insertedEdgeBound (xa xi xj xb dai w djb : Int)
    (ha : xa-xi ≤ dai) (he : xi-xj ≤ w) (hb : xj-xb ≤ djb) :
    xa-xb ≤ dai+w+djb := by omega

/-- A violated negative cycle excludes that branch. -/
theorem negativeCycle (xi xj w back : Int)
    (he : xi-xj ≤ w) (hb : xj-xi ≤ back) : 0 ≤ w+back := by omega

#print axioms parityCompression
#print axioms inclusiveDisjoint
#print axioms avoidInterval
#print axioms insertedEdgeBound
#print axioms negativeCycle

end DifferenceBounds
