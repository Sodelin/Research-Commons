import Init

namespace ObservableDescent

def Compatible {C A : Type} (names : C → A → Prop) (test : C → Prop) : Prop :=
  ∀ ⦃x y a⦄, names x a → names y a → (test x ↔ test y)

def observed {C A : Type} (names : C → A → Prop) (test : C → Prop) (a : A) : Prop :=
  ∃ x, names x a ∧ test x

/-- One fixed predicate rather than a coverage or induction scheme.
    The carrier may contain other states and names may alias. -/
theorem descends_iff {C A : Type} (names : C → A → Prop) (test : C → Prop) :
    (∃ inspect : A → Prop, ∀ x a, names x a → (inspect a ↔ test x)) ↔
    Compatible names test := by
  constructor
  · rintro ⟨inspect, exactOn⟩ x y a hx hy
    exact (exactOn x a hx).symm.trans (exactOn y a hy)
  · intro agree
    refine ⟨observed names test, ?_⟩
    intro x a hx
    exact ⟨fun ⟨y,hy,yes⟩ => (agree hy hx).mp yes, fun yes => ⟨x,hx,yes⟩⟩

theorem agrees_on_covered {C A : Type} {names : C → A → Prop} {test : C → Prop}
    {f g : A → Prop} (hf : ∀ x a, names x a → (f a ↔ test x))
    (hg : ∀ x a, names x a → (g a ↔ test x)) {a : A} (cert : ∃ x, names x a) :
    f a ↔ g a :=
  match cert with
  | ⟨x,h⟩ => (hf x a h).trans (hg x a h).symm

theorem opposite_answers_obstruct {C A : Type} {names : C → A → Prop} {test : C → Prop}
    {x y a} (hx : names x a) (hy : names y a) (hit : test x) (miss : ¬test y) :
    ¬ (∃ inspect : A → Prop, ∀ c a, names c a → (inspect a ↔ test c)) :=
  fun h => miss (((descends_iff names test).mp h hx hy).mp hit)

/-- If a state already carries a usable name, its decision procedure
    can be passed directly through; no enumeration or carrier recursor. -/
def decideObserved {C A : Type} {names : C → A → Prop} {test : C → Prop}
    (agree : Compatible names test) (dec : ∀ c, Decidable (test c)) {a : A}
    (cert : {x : C // names x a}) : Decidable (observed names test a) :=
  match dec cert.val with
  | .isTrue hit => .isTrue ⟨cert.val,cert.property,hit⟩
  | .isFalse miss => .isFalse (fun ⟨_,hx,yes⟩ => miss ((agree hx cert.property).mp yes))

#print axioms descends_iff
#print axioms agrees_on_covered
#print axioms opposite_answers_obstruct
#print axioms decideObserved

/-- All even (and all odd) phrase lengths alias, but parity remains
    exactly observable. The special label zero cannot be recovered. -/
def parityNames (n : Nat) (b : Bool) : Prop := b = decide (n%2=1)

theorem parity_compatible : Compatible parityNames (fun n => n%2=1) := by
  intro x y b hx hy
  unfold parityNames at hx hy
  constructor
  · intro yes
    have h : decide (y%2=1) = true := by
      rw [← hy,hx]
      exact decide_eq_true yes
    exact of_decide_eq_true h
  · intro yes
    have h : decide (x%2=1) = true := by
      rw [← hx,hy]
      exact decide_eq_true yes
    exact of_decide_eq_true h

theorem zero_not_observable_from_parity :
    ¬ (∃ p : Bool → Prop, ∀ n b, parityNames n b → (p b ↔ n=0)) :=
  opposite_answers_obstruct
    (show parityNames 0 false by rfl) (show parityNames 2 false by rfl)
    (show (0:Nat)=0 by decide) (show ¬(2:Nat)=0 by decide)

#print axioms parity_compatible
#print axioms zero_not_observable_from_parity
end ObservableDescent
