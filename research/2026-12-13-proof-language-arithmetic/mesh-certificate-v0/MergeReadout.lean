import Lean
set_option autoImplicit false
namespace MergeReadout

variable {S I : Type}
variable (lt : S → S → Prop) (le : S → S → Prop)
variable (lo hi : I → S)

theorem cross (refines : I → I → Prop) (score : I → S)
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (valid : ∀ {i k}, refines k i → le (lo i) (score k) ∧ le (score k) (hi i))
    (merge : ∀ i j, ∃ k, refines k i ∧ refines k j) :
    ∀ i j, le (lo i) (hi j) := by
  intro i j
  obtain ⟨k, hk, hj⟩ := merge i j
  exact trans (valid hk).1 (valid hj).2

def Below (p : S) : Prop := ∃ i, lt p (lo i)
def Above (p : S) : Prop := ∃ i, lt (hi i) p

-- Narrowness in order form: a sufficiently fine bracket cannot cover
-- both ends of a given strict gap. No metric, addition, or limit.
theorem located
    (compare : ∀ a b : S, lt a b ∨ le b a)
    (narrow : ∀ {p q}, lt p q → ∃ i, ¬ (le (lo i) p ∧ le q (hi i)))
    {p q : S} (gap : lt p q) :
    Below lt lo p ∨ Above lt hi q := by
  obtain ⟨i, hiGap⟩ := narrow gap
  rcases compare p (lo i) with h | h
  · exact Or.inl ⟨i,h⟩
  · rcases compare (hi i) q with h' | h'
    · exact Or.inr ⟨i,h'⟩
    · exact False.elim (hiGap ⟨h,h'⟩)

theorem disjoint
    (chain : ∀ {a b c}, lt a b → le b c → lt a c)
    (irrefl : ∀ a, ¬ lt a a)
    (crossing : ∀ i j, le (lo i) (hi j)) {p : S}
    (down : Below lt lo p) (up : Above lt hi p)
    (strictTrans : ∀ {a b c}, lt a b → lt b c → lt a c) : False := by
  obtain ⟨i,hi⟩ := down
  obtain ⟨j,hj⟩ := up
  exact irrefl p (strictTrans (chain hi (crossing i j)) hj)

-- A different implementation may use a different type of grid.
-- If its bands cross with the first family and can resolve every gap,
-- it decodes the same lower readout. Apply twice for equality.
theorem transportBelow {J : Type} (lo' hi' : J → S)
    (between : ∀ {a b}, lt a b → ∃ c, lt a c ∧ lt c b)
    (compare : ∀ a b, lt a b ∨ le b a)
    (weak : ∀ {a b}, lt a b → le a b)
    (upward : ∀ {a b c}, lt a b → le b c → lt a c)
    (mixed : ∀ i j, le (lo i) (hi' j))
    (narrow' : ∀ {a b}, lt a b → ∃ j, ¬ (le (lo' j) a ∧ le b (hi' j)))
    {p : S} (h : Below lt lo p) : Below lt lo' p := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨q,hpq,hqi⟩ := between hi
  obtain ⟨j,hj⟩ := narrow' hpq
  rcases compare p (lo' j) with h' | h'
  · exact ⟨j,h'⟩
  · have qhi : le q (hi' j) := weak (upward hqi (mixed i j))
    exact False.elim (hj ⟨h',qhi⟩)

#print axioms cross
#print axioms located
#print axioms disjoint
#print axioms transportBelow
end MergeReadout
