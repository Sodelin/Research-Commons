import ExactContextLanguage0700

namespace ExactSectionLanguage0705
open ExactContextLanguage0700

variable {S A O P : Type}

def prepareStep (encode : S → P) (pick : P → S) (step : S → A → S)
    (p : P) (a : A) : P := encode (step (pick p) a)

def prepareSee (pick : P → S) (see : S → O) (p : P) : O := see (pick p)

theorem implemented_exactly
    (step : S → A → S) (see : S → O)
    (encode : S → P) (pick : P → S)
    (rep : ∀ p, encode (pick p) = p)
    (sound : ∀ s t, encode s = encode t → Same step see s t)
    (precise : ∀ s t, Same step see s t → encode s = encode t) :
    (∀ s a, encode (step s a) = prepareStep encode pick step (encode s) a) ∧
    (∀ s, see s = prepareSee pick see (encode s)) :=
  ⟨fun s a => precise _ _ (same_step step see _ _ a
      (sound _ _ (rep (encode s)).symm)),
   fun s => same_visible step see _ _ (sound _ _ (rep (encode s)).symm)⟩

theorem unique_implementation
    (step : S → A → S) (see : S → O)
    (encode : S → P) (pick : P → S) (rep : ∀ p, encode (pick p) = p)
    (step' : P → A → P) (see' : P → O)
    (squares : ∀ s a, encode (step s a) = step' (encode s) a)
    (visible : ∀ s, see s = see' (encode s)) :
    (∀ p a, prepareStep encode pick step p a = step' p a) ∧
    (∀ p, prepareSee pick see p = see' p) :=
  ⟨fun p a => (squares (pick p) a).trans (congrArg (fun q => step' q a) (rep p)),
   fun p => (visible (pick p)).trans (congrArg see' (rep p))⟩

theorem universal_factor
    (step : S → A → S) (see : S → O)
    (encode : S → P)
    (precise : ∀ s t, Same step see s t → encode s = encode t)
    {Q : Type} (other : S → Q) (pick' : Q → S) (rep' : ∀ q, other (pick' q) = q)
    (otherStep : Q → A → Q) (otherSee : Q → O)
    (otherStepEq : ∀ s a, other (step s a) = otherStep (other s) a)
    (otherSeeEq : ∀ s, see s = otherSee (other s)) :
    (∀ s, encode (pick' (other s)) = encode s) ∧
    (∀ (f : Q → P), (∀ s, f (other s) = encode s) → ∀ q, f q = encode (pick' q)) :=
  ⟨fun s => precise _ _ (exact_compression step see other otherStep otherSee
    otherStepEq otherSeeEq _ _ (rep' (other s))),
   fun f hf q => (congrArg f (rep' q).symm).trans (hf (pick' q))⟩

#print axioms implemented_exactly
#print axioms unique_implementation
#print axioms universal_factor
end ExactSectionLanguage0705
