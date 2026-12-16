import JoinObservations0500

set_option autoImplicit false
universe u v w
namespace ObservationPatchGluing0530

variable {X : Type u} {I : Type v} {V : X → Type w}
variable {P : I → X → Prop}

/-- A local report contains values, not merely existential possible values. -/
abbrev Locals (P : I → X → Prop) (V : X → Type w) :=
  (i : I) → (x : X) → P i x → V x

def Coherent (s : Locals P V) : Prop :=
  ∀ i j x (hi : P i x) (hj : P j x), s i x hi = s j x hj

def Restricts (g : (x : X) → V x) (s : Locals P V) : Prop :=
  ∀ i x (hi : P i x), g x = s i x hi

/-- Membership witnesses in an indexed cover, not representatives of a quotient. -/
abbrev Cover (P : I → X → Prop) := (x : X) → {i : I // P i x}

def glue (c : Cover P) (s : Locals P V) (x : X) : V x :=
  s (c x).1 x (c x).2

theorem restrictsGlue (c : Cover P) {s : Locals P V} (h : Coherent s) :
    Restricts (glue c s) s :=
  fun i x hi => h (c x).1 i x (c x).2 hi

theorem coherentOfGlobal {s : Locals P V} {g : (x : X) → V x}
    (h : Restricts g s) : Coherent s :=
  fun i j x hi hj => (h i x hi).symm.trans (h j x hj)

theorem uniquePointwise (c : Cover P) {s : Locals P V}
    {g g' : (x : X) → V x} (h : Restricts g s) (h' : Restricts g' s) :
    ∀ x, g x = g' x :=
  fun x => (h (c x).1 x (c x).2).trans (h' (c x).1 x (c x).2).symm

theorem coherenceIffUniquePointwise (c : Cover P) (s : Locals P V) :
    Coherent s ↔ ∃ g, Restricts g s ∧ ∀ g', Restricts g' s → ∀ x, g' x = g x :=
  ⟨fun h => ⟨glue c s, restrictsGlue c h,
    fun _ h' => uniquePointwise c h' (restrictsGlue c h)⟩,
   fun ⟨_, h, _⟩ => coherentOfGlobal h⟩

theorem coherenceIffUnique (c : Cover P) (s : Locals P V) :
    Coherent s ↔ ∃ g, Restricts g s ∧ ∀ g', Restricts g' s → g' = g :=
  ⟨fun h => ⟨glue c s, restrictsGlue c h,
    fun _ h' => funext (uniquePointwise c h' (restrictsGlue c h))⟩,
   fun ⟨_, h, _⟩ => coherentOfGlobal h⟩

theorem coverIndependent (c c' : Cover P) {s : Locals P V} (h : Coherent s) :
    ∀ x, glue c s x = glue c' s x :=
  fun x => h (c x).1 (c' x).1 x (c x).2 (c' x).2

/-- A finite listed cover with decidable membership gives a computable cover;
    no DecidableEq for indices and no representative-choice axiom. -/
def coveringIndex (d : ∀ i x, Decidable (P i x)) (x : X) :
    (is : List I) → (∃ i, i ∈ is ∧ P i x) → {i : I // P i x}
  | [], h => False.elim (by
      obtain ⟨_, hi, _⟩ := h
      exact List.not_mem_nil hi)
  | i :: is, h =>
      match d i x with
      | isTrue hi => ⟨i, hi⟩
      | isFalse hn =>
        coveringIndex d x is (by
          obtain ⟨j, hj, hp⟩ := h
          cases hj with 
          | head => exact False.elim (hn hp)
          | tail _ htail => exact ⟨j, htail, hp⟩)

def coverFromList (d : ∀ i x, Decidable (P i x))
    (is : List I) (h : ∀ x, ∃ i, i ∈ is ∧ P i x) : Cover P :=
  fun x => coveringIndex d x is (h x)

/-- If every admissibility law is patch-local, satisfaction can be glued too.
    The unrestricted section theorem alone does not provide this factorization. -/
theorem gluesAdmissible (c : Cover P) {s : Locals P V} (h : Coherent s)
    (legal : ((x : X) → V x) → Prop)
    (localLegal : (i : I) → ((x : X) → P i x → V x) → Prop)
    (transport : ∀ i a b, (∀ x hx, a x hx = b x hx) →
      localLegal i a → localLegal i b)
    (localToGlobal : ∀ g, (∀ i, localLegal i (fun x _ => g x)) → legal g)
    (each : ∀ i, localLegal i (s i)) : legal (glue c s) :=
  localToGlobal _ fun i =>
    transport i _ _ (fun x hx => (restrictsGlue c h i x hx).symm) (each i)

#print axioms restrictsGlue
#print axioms coherenceIffUniquePointwise
#print axioms coherenceIffUnique
#print axioms coverIndependent
#print axioms coverFromList
#print axioms gluesAdmissible
end ObservationPatchGluing0530


namespace ObservationPatchGluing0530.Counterexample

def singletonPatch (i x : Bool) : Prop := i = x
def zeroReport : Locals singletonPatch (fun _ => Bool) := fun _ _ _ => false
def distinctCoordinates (g : Bool → Bool) : Prop := g false ≠ g true

/-- Individually realizable, overlapping coherently, but not jointly realizable. -/
theorem noAdmissibleGluing :
    Coherent zeroReport ∧
    (∀ i, ∃ g, distinctCoordinates g ∧ ∀ x (hx : singletonPatch i x),
      g x = zeroReport i x hx) ∧
    ¬ ∃ g, distinctCoordinates g ∧ Restricts g zeroReport := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro i
    refine ⟨fun x => x ^^ i, ?_, ?_⟩
    · cases i <;> intro h <;> contradiction
    · intro x hx
      change i = x at hx
      subst x
      cases i <;> rfl
  · intro h
    obtain ⟨g, hg, hr⟩ := h
    exact hg ((hr false false rfl).trans (hr true true rfl).symm)

#print axioms noAdmissibleGluing
end ObservationPatchGluing0530.Counterexample
