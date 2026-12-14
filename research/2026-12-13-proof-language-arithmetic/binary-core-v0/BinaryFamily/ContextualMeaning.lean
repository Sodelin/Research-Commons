import Init

namespace ContextualMeaning

/-- Only observations that can actually be made after a permitted future
    action define what it means to preserve behavior. -/
def Same {A O : Type} (allowed : (A → A) → Prop) (observe : A → O) (x y : A) : Prop :=
  ∀ next, allowed next → observe (next x) = observe (next y)

theorem preserves_observation {A O : Type} {allowed : (A → A) → Prop}
    {observe : A → O} (empty : allowed id) {x y} (h : Same allowed observe x y) :
    observe x = observe y := h id empty

theorem stable_under_passing {A O : Type} {allowed : (A → A) → Prop}
    {observe : A → O}
    (closed : ∀ {f g}, allowed f → allowed g → allowed (g ∘ f))
    {step : A → A} (hs : allowed step) {x y} (h : Same allowed observe x y) :
    Same allowed observe (step x) (step y) :=
  fun next hn => h (next ∘ step) (closed hs hn)

/-- Every stable abstraction that preserves observations must distinguish
    any two states that a permitted future observation distinguishes. -/
theorem coarsest_sound {A O : Type} {allowed : (A → A) → Prop}
    {observe : A → O} (candidate : A → A → Prop)
    (now : ∀ {x y}, candidate x y → observe x = observe y)
    (later : ∀ {x y next}, candidate x y → allowed next → candidate (next x) (next y))
    {x y} (h : candidate x y) : Same allowed observe x y :=
  fun _ hn => now (later h hn)

#print axioms preserves_observation
#print axioms stable_under_passing
#print axioms coarsest_sound
end ContextualMeaning
