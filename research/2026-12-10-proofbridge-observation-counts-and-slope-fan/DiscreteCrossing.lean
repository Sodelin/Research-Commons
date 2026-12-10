import Std

namespace DiscreteCrossing

def closeSteps : List Int → Prop
  | a :: b :: tail => b - a ≤ 2 ∧ closeSteps (b :: tail)
  | _ => True

theorem near_zero_from (a : Int) (rest : List Int) (b : Int)
    (left : a ≤ 0)
    (last : (a :: rest).getLast? = some b)
    (right : 0 ≤ b)
    (steps : closeSteps (a :: rest)) :
    ∃ x ∈ a :: rest, -1 ≤ x ∧ x ≤ 1 := by
  induction rest generalizing a with
  | nil =>
    simp at last
    refine ⟨a, by simp, ?_, ?_⟩ <;> omega
  | cons y ys ih =>
    by_cases h : -1 ≤ a
    · exact ⟨a, by simp, h, by omega⟩
    · have hs : y - a ≤ 2 ∧ closeSteps (y :: ys) := steps
      have hy : y ≤ 0 := by omega
      have hl : (y :: ys).getLast? = some b := by
        simpa using last
      obtain ⟨x,hx,hlo,hhi⟩ := ih y hy hl hs.2
      exact ⟨x,List.mem_cons_of_mem a hx,hlo,hhi⟩

/-- Even integer sequences with steps at most two hit zero when crossing upward. -/
theorem even_hits_zero (a : Int) (rest : List Int) (b : Int)
    (left : a ≤ 0) (last : (a :: rest).getLast? = some b)
    (right : 0 ≤ b) (steps : closeSteps (a :: rest))
    (parity : ∀ x ∈ a :: rest, x % 2 = 0) :
    0 ∈ a :: rest := by
  obtain ⟨x,hx,hl,hu⟩ := near_zero_from a rest b left last right steps
  have he := parity x hx
  have hz : x = 0 := by omega
  simpa [hz] using hx

#print axioms even_hits_zero
end DiscreteCrossing
