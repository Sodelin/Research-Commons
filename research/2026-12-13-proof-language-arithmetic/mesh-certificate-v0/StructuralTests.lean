import Init
set_option autoImplicit false
namespace StructuralTests
universe u v w
def Same {A : Type u} {I : Type v} (read : I → A → Prop) (x y : A) : Prop :=
  ∀ i, read i x ↔ read i y

theorem same_equiv {A : Type u} {I : Type v} (read : I → A → Prop) :
    Equivalence (Same read) :=
  ⟨fun _ _ => Iff.rfl, fun a i => (a i).symm, fun a b i => (a i).trans (b i)⟩

-- The only condition on a context is pointwise replacement by an
-- admitted test. There is no ordering or composition of contexts.
def Covered {A : Type u} {I : Type v} {C : Type w}
    (read : I → A → Prop) (ctx : C → A → A) : Prop :=
  ∀ c i, ∃ j, ∀ a, read j a ↔ read i (ctx c a)

theorem context_preserves {A : Type u} {I : Type v} {C : Type w}
    (read : I → A → Prop) (ctx : C → A → A) (h : Covered read ctx)
    (c : C) {x y : A} (s : Same read x y) : Same read (ctx c x) (ctx c y) := by
  intro i
  obtain ⟨j,hj⟩ := h c i
  exact (hj x).symm.trans ((s j).trans (hj y))

-- A separate grouping relation yields no extra distinctions exactly
-- when the tests respect it, and loses none exactly when they separate it.
theorem recover_if_exact {A : Type u} {I : Type v} (read : I → A → Prop)
    (S : A → A → Prop)
    (safe : ∀ x y, S x y → Same read x y)
    (enough : ∀ x y, Same read x y → S x y) :
    ∀ x y, Same read x y ↔ S x y :=
  fun x y => ⟨enough x y,safe x y⟩

#print axioms same_equiv
#print axioms context_preserves
#print axioms recover_if_exact
end StructuralTests
