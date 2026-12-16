namespace HiddenModelElimination0627

universe u v
variable {V : Type u} {H : Type v}
def Visible (full : V → H → Prop) (x : V) : Prop := ∃ h, full x h

/-- Exact model extension/restriction suffices for all visible background
conditions and consequences; no compactness or excluded middle is needed. -/
theorem sameObservableConsequences
    (base : V → Prop) (full : V → H → Prop)
    (reduct : ∀ x h, full x h → base x)
    (expand : ∀ x, base x → Visible full x)
    (background conclusion : V → Prop) :
    (∀ x, base x → background x → conclusion x) ↔
      (∀ x h, full x h → background x → conclusion x) := by
  constructor
  · intro small x h hf b
    exact small x (reduct x h hf) b
  · intro large x hx b
    obtain ⟨h,hf⟩ := expand x hx
    exact large x h hf b

/-- When all predicates are allowed, agreement of consequences is exactly
agreement of realized visible states. -/
theorem exactAgreementOnAllVisibleClaims
    (base : V → Prop) (full : V → H → Prop) :
    (∀ x, base x ↔ Visible full x) ↔
    (∀ conclusion : V → Prop,
      (∀ x, base x → conclusion x) ↔
      (∀ x h, full x h → conclusion x)) := by
  constructor
  · intro equivalence conclusion
    constructor
    · intro small x h hf
      exact small x ((equivalence x).mpr ⟨h,hf⟩)
    · intro large x b
      obtain ⟨h,hf⟩ := (equivalence x).mp b
      exact large x h hf
  · intro consequences x
    constructor
    · exact (consequences (Visible full)).mpr (fun _ h hf => ⟨h,hf⟩) x
    · intro ⟨h,hf⟩
      exact (consequences base).mp (fun _ b => b) x h hf

def exampleFull (p q : Bool) : Prop := q = true → p = true

theorem everyVisibleStateExpands (p : Bool) : Visible exampleFull p :=
  ⟨false,fun e => Bool.noConfusion e⟩

/-- Exact preservation of visible possibilities does not reconstruct
the discarded parameter, even in a finite example. -/
theorem expansionNeedNotBeUnique :
    exampleFull true false ∧ exampleFull true true ∧ (false : Bool) ≠ true :=
  ⟨fun _ => rfl,fun _ => rfl,Bool.noConfusion⟩

#print axioms sameObservableConsequences
#print axioms exactAgreementOnAllVisibleClaims
#print axioms everyVisibleStateExpands
#print axioms expansionNeedNotBeUnique
end HiddenModelElimination0627
