import ContextualMarks0528
set_option autoImplicit false
namespace ContextBasis0530
open ContextualMarks0528 (Context eval Ctx)
universe u v w
variable {A : Type u} {T : Type v} {S : Type w}
inductive Formula (S : Type w) where
  | base : S → Formula S
  | yes : Formula S
  | no : Formula S
  | both : Formula S → Formula S → Formula S
  | either : Formula S → Formula S → Formula S
def holds (F : S → A → Prop) : Formula S → A → Prop
  | .base s,x => F s x
  | .yes,_ => True
  | .no,_ => False
  | .both q r,x => holds F q x ∧ holds F r x
  | .either q r,x => holds F q x ∨ holds F r x
theorem formulaPreserves {F : S → A → Prop} {x y : A}
    (h : ∀ s, F s x → F s y) (q : Formula S) : holds F q x → holds F q y := by
  induction q with
  | base s => exact h s
  | yes => exact id
  | no => exact id
  | both p q hp hq => exact fun v => ⟨hp v.1,hq v.2⟩
  | either p q hp hq => exact fun v => v.elim (fun v0 => .inl (hp v0)) (fun v1 => .inr (hq v1))
/-- Recover an arbitrary contextual comparison from positive definitions using just the retained tests. -/
theorem positiveBasis {j : A → A → A} {P : T → A → Prop} {F : S → A → Prop}
    (definable : ∀ c t, ∃ q : Formula S, ∀ x, P t (eval j c x) ↔ holds F q x)
    (original : ∀ s, ∃ c t, ∀ x, F s x ↔ P t (eval j c x))
    {x y : A} : Ctx j P x y ↔ (∀ s, F s x → F s y) := by
  constructor
  · intro h s a
    obtain ⟨c,t,E⟩ := original s
    exact (E y).mpr (h c t ((E x).mp a))
  · intro h c t p
    obtain ⟨q,E⟩ := definable c t
    exact (E y).mpr (formulaPreserves h q ((E x).mp p))
/-- Giving every positive observation its negative dual forces directed
comparison to be reversible, not necessarily equality of raw objects. -/
theorem dualsMakeSymmetric {j : A → A → A} {P : T → A → Prop}
    (duals : ∀ t, ∃ s, ∀ x, P s x ↔ ¬P t x)
    (stable : ∀ t x, (¬¬P t x) → P t x) {x y : A} (h : Ctx j P x y) : Ctx j P y x := by
  intro c t p
  apply stable
  intro n
  obtain ⟨s,E⟩ := duals t
  exact (E _).mp (h c s ((E _).mpr n)) p
#print axioms formulaPreserves
#print axioms positiveBasis
#print axioms dualsMakeSymmetric
end ContextBasis0530
