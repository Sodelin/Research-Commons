import Init

namespace GenerationBoundary

def Closed {A : Type} (z : A) (s : A → A) (p : A → Prop) : Prop :=
  p z ∧ ∀ x, p x → p (s x)

/-- Define the generated part by its behavior against every closed
    predicate, with no list, iteration count, or inductive datatype. -/
def Forced {A : Type} (z : A) (s : A → A) (a : A) : Prop :=
  ∀ p : A → Prop, Closed z s p → p a

theorem forcedRoot {A : Type} (z : A) (s : A → A) : Forced z s z :=
  fun _ h => h.1

theorem forcedNext {A : Type} {z : A} {s : A → A} {a : A}
    (h : Forced z s a) : Forced z s (s a) :=
  fun p hp => hp.2 a (h p hp)

theorem coverage_is_induction {A : Type} (z : A) (s : A → A) :
    (∀ a, Forced z s a) ↔ (∀ p : A → Prop, Closed z s p → ∀ a, p a) :=
  ⟨fun cover p h a => cover a p h, fun ind a p h => ind p h a⟩

#print axioms forcedRoot
#print axioms forcedNext
#print axioms coverage_is_induction
end GenerationBoundary
