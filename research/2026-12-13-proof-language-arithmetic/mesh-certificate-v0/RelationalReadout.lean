import Init
set_option autoImplicit false
namespace RelationalReadout
universe u v w

-- The state stores only the allowed pairing relation.
structure Match {A : Type u} {B : Type v} (R : A → B → Prop) : Prop where
  fromLeft : ∀ a, ∃ b, R a b
  fromRight : ∀ b, ∃ a, R a b
  rightUnique : ∀ a b b', R a b → R a b' → b = b'
  leftUnique : ∀ a a' b, R a b → R a' b → a = a'

-- Not even unique pairing is required for transport of these statements.
theorem transfer {A : Type u} {B : Type v}
    (R : A → B → Prop) (P : A → Prop) (Q : B → Prop)
    (coverL : ∀ a, ∃ b, R a b) (coverR : ∀ b, ∃ a, R a b)
    (compatible : ∀ a b, R a b → (P a ↔ Q b)) :
    (∀ a, P a) ↔ (∀ b, Q b) :=
  ⟨fun h b => Exists.elim (coverR b) (fun a hab => (compatible a b hab).mp (h a)),
   fun h a => Exists.elim (coverL a) (fun b hab => (compatible a b hab).mpr (h b))⟩

-- An abstract family of unnamed classes. A relation is explicitly
-- supplied; no representative, list, quotient type or numeric rank is.
def Respects {A : Type u} {V : Type v} (R : A → A → Prop) (f : A → V) : Prop :=
  ∀ a b, R a b → f a = f b

theorem indistinguishable_iff {A : Type u} (R : A → A → Prop)
    (dec : DecidableRel R) (hr : ∀ x, R x x) (hs : ∀ {x y}, R x y → R y x)
    (ht : ∀ {x y z}, R x y → R y z → R x z) (a b : A) :
    (∀ f : A → Bool, Respects R f → f a = f b) ↔ R a b := by
  refine ⟨?_, fun hab f hf => hf a b hab⟩
  letI : DecidableRel R := dec
  let probe : A → Bool := fun c => decide (R a c)
  have hp : Respects R probe := by
    intro x y hxy
    have hh : R a x ↔ R a y :=
      ⟨fun hx => ht hx hxy, fun hy => ht hy (hs hxy)⟩
    by_cases hx : R a x
    · simp [probe, hx, hh.mp hx]
    · have hy : ¬ R a y := fun hy => hx (hh.mpr hy)
      simp [probe, hx, hy]
  intro h
  have e := h probe hp
  by_cases hab : R a b
  · exact hab
  · simp [probe, hr a, hab] at e

-- No default payload or totality rule is needed for this test.
-- Keeping the relation is safe for every payload from the family iff
-- the relation lies in the intersection of their indistinguishability tests.
theorem safe_for_family {A : Type u} {I : Type v} {V : Type w}
    (R : A → A → Prop) (read : I → A → V) :
    (∀ i, Respects R (read i)) ↔ (∀ a b, R a b → ∀ i, read i a = read i b) :=
  ⟨fun h a b hab i => h i a b hab, fun h i a b hab => h a b hab i⟩

-- General common-bracket transfer: a match transports every bracket
-- test unchanged when the actual ordered readout is preserved.
theorem bracket_transfer {A : Type u} {B : Type v} {V : Type w}
    (R : A → B → Prop) (coverL : ∀ a, ∃ b, R a b) (coverR : ∀ b, ∃ a, R a b)
    (f : A → V) (g : B → V) (same : ∀ a b, R a b → f a = g b)
    (band : V → Prop) :
    (∀ a, band (f a)) ↔ (∀ b, band (g b)) :=
  transfer R _ _ coverL coverR (fun a b hab => (same a b hab) ▸ Iff.rfl)

-- An erased-name class that merges distinct observations is not sound.
theorem collapsed_bits_fail : ¬ Respects (fun (_ _ : Bool) => True) id :=
  fun h => Bool.noConfusion (h false true True.intro)

#print axioms transfer
#print axioms indistinguishable_iff
#print axioms safe_for_family
#print axioms bracket_transfer
#print axioms collapsed_bits_fail
end RelationalReadout
