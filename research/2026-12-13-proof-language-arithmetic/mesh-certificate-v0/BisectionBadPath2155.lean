import GaugeBar
set_option autoImplicit false
namespace CoefficientPole.BisectionBadPath2155
open ModulusZone (Value)
open RelationalTail (mid)
open GaugeBar (Child Branch Bar)

def step (Good : Value → Value → Prop) [∀ x y, Decidable (Good x y)]
    (p : Value × Value) : Value × Value :=
  if Good p.1 (mid p.1 p.2) then (mid p.1 p.2,p.2) else (p.1,mid p.1 p.2)

def walk (Good : Value → Value → Prop) [∀ x y, Decidable (Good x y)]
    (a b : Value) : Nat → Value × Value
  | 0 => (a,b)
  | n+1 => step Good (walk Good a b n)

theorem branch (Good : Value → Value → Prop) [∀ x y, Decidable (Good x y)] (a b : Value) :
    Branch a b (fun n => (walk Good a b n).1) (fun n => (walk Good a b n).2) := by
  refine ⟨rfl,rfl,?_⟩
  intro i
  unfold Child
  simp only [walk,step]
  split
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem staysBad (Good : Value → Value → Prop) [∀ x y, Decidable (Good x y)]
    (merge : ∀ x y, Good x (mid x y) → Good (mid x y) y → Good x y)
    {a b : Value} (B : ¬Good a b) :
    ∀ n, ¬Good (walk Good a b n).1 (walk Good a b n).2 := by
  intro n
  induction n with
  | zero => exact B
  | succ n ih =>
    simp only [walk,step]
    split
    · next h => exact fun q => ih (merge _ _ h q)
    · next h => exact h

theorem decidable_bar (a b : Value)
    (Good : Value → Value → Prop) [∀ x y, Decidable (Good x y)]
    (merge : ∀ x y, Good x (mid x y) → Good (mid x y) y → Good x y)
    (hit : ∀ l r, Branch a b l r → ∃ i, Good (l i) (r i)) :
    Good a b := by
  by_cases H : Good a b
  · exact H
  · obtain ⟨i,I⟩ := hit _ _ (branch Good a b)
    exact False.elim (staysBad Good merge H i I)

/-- No branch-selection function is assumed: the only extra operation is
the propositional decision for the left child (and for the root). -/
theorem classical_bar (a b : Value) : Bar a b := by
  intro Good merge hit
  letI (x y : Value) : Decidable (Good x y) := Classical.propDecidable _
  exact decidable_bar a b Good merge hit

#print axioms branch
#print axioms staysBad
#print axioms decidable_bar
#print axioms classical_bar
end CoefficientPole.BisectionBadPath2155
