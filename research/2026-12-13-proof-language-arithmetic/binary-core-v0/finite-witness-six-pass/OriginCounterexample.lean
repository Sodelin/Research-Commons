import Init

namespace OriginBoundary

def PositiveReflection {A : Type} (z : A) (s : A → A) : Prop :=
  ∀ x y, x ≠ z → y ≠ z → s x = s y → x = y

def BoundaryReflection {A : Type} (z : A) (s : A → A) : Prop :=
  ∀ x, s x = s z → x = z

def FullReflection {A : Type} (s : A → A) : Prop :=
  ∀ x y, s x = s y → x = y

/-- Positives need not be compared to the zero predecessor in pairs:
    a single distinguished boundary family fills exactly this gap. -/
theorem reflection_iff_two_checks {A : Type} [DecidableEq A] (z : A) (s : A → A) :
    FullReflection s ↔ PositiveReflection z s ∧ BoundaryReflection z s := by
  constructor
  · intro h
    exact ⟨fun x y _ _ e => h x y e, fun x e => h x z e⟩
  · intro ⟨h,b⟩ x y e
    by_cases hx : x=z
    · cases hx
      exact (b y e.symm).symm
    · by_cases hy : y=z
      · cases hy
        exact b x e
      · exact h x y hx hy e

/-- Zero separation and no short cycles force four different initial
    observations, but this does not bound the period on later states. -/
theorem four_initial_distinct {A : Type} (z : A) (s : A → A)
    (zero_gap : ∀ x, s x ≠ z)
    (one_gap : ∀ x, s x ≠ x)
    (two_gap : ∀ x, s (s x) ≠ x) :
    z ≠ s z ∧ z ≠ s (s z) ∧ z ≠ s (s (s z)) ∧
    s z ≠ s (s z) ∧ s z ≠ s (s (s z)) ∧ s (s z) ≠ s (s (s z)) :=
  ⟨fun h => zero_gap z h.symm,
   fun h => zero_gap (s z) h.symm,
   fun h => zero_gap (s (s z)) h.symm,
   fun h => one_gap (s z) h.symm,
   fun h => two_gap (s z) h.symm,
   fun h => one_gap (s (s z)) h.symm⟩

inductive Four where
  | z | a | b | c
deriving DecidableEq

def next : Four → Four
  | .z => .a
  | .a => .b
  | .b => .c
  | .c => .a

theorem zero_has_no_predecessor (x : Four) : next x ≠ .z := by
  cases x <;> decide

theorem no_short_alias (x : Four) : next x ≠ x ∧ next (next x) ≠ x := by
  cases x <;> decide

theorem reflects_positive : PositiveReflection Four.z next := by
  intro x y
  cases x <;> cases y <;> decide

theorem actual_alias : next Four.z = next (next (next (next Four.z))) := rfl

theorem boundary_fails : ¬ BoundaryReflection Four.z next :=
  fun h => (by decide : Four.c ≠ Four.z) (h Four.c rfl)

theorem reachable_four (x : Four) :
    x = .z ∨ x = next .z ∨ x = next (next .z) ∨ x = next (next (next .z)) := by
  cases x <;> decide

#print axioms reflection_iff_two_checks
#print axioms four_initial_distinct
#print axioms zero_has_no_predecessor
#print axioms no_short_alias
#print axioms reflects_positive
#print axioms actual_alias
#print axioms boundary_fails
#print axioms reachable_four
end OriginBoundary
