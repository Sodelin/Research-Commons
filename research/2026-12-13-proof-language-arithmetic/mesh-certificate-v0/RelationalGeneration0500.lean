import Init
set_option autoImplicit false
namespace CoefficientPole.RelationalGeneration0500
universe u v
variable {A : Type u}

def Stable (R : A → A → Prop) (P : A → Prop) : Prop :=
  ∀ x y, R x y → P x → P y

def Basis (S : A → Prop) (P : A → Prop) : Prop :=
  ∀ x, S x → P x

/-- Least predicate specified by intersection of all admissible predicates.
    This uses impredicative Prop, not a new generation axiom. -/
def Generated (S : A → Prop) (R : A → A → Prop) (x : A) : Prop :=
  ∀ P : A → Prop, Basis S P → Stable R P → P x

theorem seed {S : A → Prop} {R : A → A → Prop} :
    Basis S (Generated S R) :=
  fun _ h _ I _ => I _ h

theorem stable {S : A → Prop} {R : A → A → Prop} :
    Stable R (Generated S R) :=
  fun _ _ r h _ I J => J _ _ r (h _ I J)

theorem least {S : A → Prop} {R : A → A → Prop} {P : A → Prop}
    (I : Basis S P) (J : Stable R P) : Basis (Generated S R) P :=
  fun _ h => h P I J

theorem inductionOn {S : A → Prop} {R : A → A → Prop} {P : A → Prop}
    {x : A} (H : Generated S R x) (I : Basis S P)
    (J : ∀ ⦃x y⦄, Generated S R x → R x y → P x → P y) : P x := by
  have E : Generated S R x ∧ P x := H (fun y => Generated S R y ∧ P y)
    (fun _ s => ⟨seed _ s,I _ s⟩) (fun _ _ r h => ⟨stable _ _ r h.1,J h.1 r h.2⟩)
  exact E.2

theorem adjunction {S P : A → Prop} {R : A → A → Prop} (C : Stable R P) :
    Basis (Generated S R) P ↔ Basis S P :=
  ⟨fun H x h => H x (seed x h),fun I => least I C⟩

theorem monotone {S T : A → Prop} {R : A → A → Prop} (H : Basis S T) :
    Basis (Generated S R) (Generated T R) :=
  least (fun x s => seed x (H x s)) stable

theorem idempotent (S : A → Prop) (R : A → A → Prop) (x : A) :
    Generated (Generated S R) R x ↔ Generated S R x :=
  ⟨least (fun _ h => h) stable x,seed x⟩

/-- Ordinary finite reachability, encoded with constructors in Lean's
    existing inductive kernel instead of a separately postulated law. -/
inductive Path (S : A → Prop) (R : A → A → Prop) : A → Prop where
  | seed {x} : S x → Path S R x
  | step {x y} : Path S R x → R x y → Path S R y

theorem pathToGenerated {S : A → Prop} {R : A → A → Prop} {x : A} :
    Path S R x → Generated S R x := by
  intro h
  induction h with
  | seed s => exact seed _ s
  | step h r ih => exact stable _ _ r ih

theorem generatedIffPath {S : A → Prop} {R : A → A → Prop} {x : A} :
    Generated S R x ↔ Path S R x :=
  ⟨fun H => H (Path S R) (fun _ s => Path.seed s) (fun _ _ r p => Path.step p r),pathToGenerated⟩

def GlobalInduction (S : A → Prop) (R : A → A → Prop) : Prop :=
  ∀ P : A → Prop, Basis S P → Stable R P → ∀ x, P x

/-- A domain-wide induction principle is exactly a coverage claim.
    Closure alone never asserts that every element is generated. -/
theorem globalIffCoverage (S : A → Prop) (R : A → A → Prop) :
    GlobalInduction S R ↔ ∀ x, Generated S R x :=
  ⟨fun I => I (Generated S R) seed stable,fun H _ I J x => H x _ I J⟩

theorem globalIffFinitePathCoverage (S : A → Prop) (R : A → A → Prop) :
    GlobalInduction S R ↔ ∀ x, Path S R x :=
  ⟨fun I x => generatedIffPath.mp ((globalIffCoverage S R).mp I x),
    fun H => (globalIffCoverage S R).mpr (fun x => generatedIffPath.mpr (H x))⟩

/-- Even a total functional transition (the identity relation) does not
    generate an unseeded point. Here the domain has exactly two elements. -/
theorem blockedExample : ¬GlobalInduction (A:=Bool) (fun x => x=false) (fun x y => x=y) := by
  intro I
  have E := I (fun x => x=false) (fun _ h => h) (fun _ _ r h => r ▸ h) true
  exact Bool.noConfusion E

variable {O : Type v}
/-- Positive or negative results of all specified tests match. -/
def Indiscernible (test : O → A → Prop) (x y : A) : Prop :=
  ∀ t, test t x ↔ test t y

theorem observationEquivalence (test : O → A → Prop) : Equivalence (Indiscernible test) := by
  constructor
  · exact fun _ _ => Iff.rfl
  · exact fun h t => (h t).symm
  · exact fun h g t => (h t).trans (g t)

theorem observationCongruence {test : O → A → Prop} {x y : A}
    (H : Indiscernible test x y) (t : O) : test t x ↔ test t y :=
  H t

def Respects (R : A → A → Prop) (test : O → A → Prop) : Prop :=
  ∀ x y, R x y → ∀ t, test t x ↔ test t y

/-- The coarsest compatible equality candidate: every test-respecting
    relation is contained in the indiscernibility relation. -/
theorem largestCompatible (test : O → A → Prop) (R : A → A → Prop) :
    Respects R test ↔ ∀ x y, R x y → Indiscernible test x y := Iff.rfl

theorem candidateRespects (test : O → A → Prop) : Respects (Indiscernible test) test :=
  fun _ _ h => h

def Separates (test : O → A → Prop) : Prop :=
  ∀ ⦃x y⦄, Indiscernible test x y → x=y

theorem observationsRecoverEquality (test : O → A → Prop) :
    Separates test ↔ ∀ x y, Indiscernible test x y ↔ x=y := by
  constructor
  · intro S x y
    exact ⟨fun h => S h,fun e => e ▸ (observationEquivalence test).refl x⟩
  · exact fun H _ _ h => (H _ _).mp h

theorem opaqueExample : Indiscernible (A:=Bool) (O:=Bool) (fun _ _ => True) false true ∧ false≠true :=
  ⟨fun _ => Iff.rfl,fun E => Bool.noConfusion E⟩

#print axioms stable
#print axioms inductionOn
#print axioms idempotent
#print axioms adjunction
#print axioms largestCompatible
#print axioms globalIffFinitePathCoverage
#print axioms blockedExample
#print axioms observationEquivalence
#print axioms observationsRecoverEquality
end CoefficientPole.RelationalGeneration0500

