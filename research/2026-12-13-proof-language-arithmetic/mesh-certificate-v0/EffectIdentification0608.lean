namespace EffectIdentification0608

universe u v w
def Determines {M : Type u} {O : Type v} {E : Type w}
    (read : M → O) (effect : M → E) : Prop :=
  ∀ ⦃a b⦄, read a = read b → effect a = effect b

def Realizable {M : Type u} {O : Type v} (read : M → O) (o : O) : Prop :=
  ∃ m, read m = o

def Guarantees {M : Type u} {O : Type v}
    (read : M → O) (effect : M → Prop) (o : O) : Prop :=
  ∀ m, read m = o → effect m

/-- The weakest certified-positive predicate, restricted to realizable data. -/
theorem weakest_positive_guarantee {M : Type u} {O : Type v}
    (read : M → O) (effect : M → Prop) (P : O → Prop) :
    (∀ m, P (read m) → effect m) ↔
      (∀ o, Realizable read o → P o → Guarantees read effect o) := by
  constructor
  · intro sufficient o _ hP m he
    apply sufficient m
    rw [he]
    exact hP
  · intro h m hP
    exact h (read m) ⟨m,rfl⟩ hP m rfl

/-- When the observable interventions are all we can vary,
    observational refinement cannot distinguish an effect-twin. -/
theorem no_refinement_of_effect_alone_recovers_mechanism
    {M : Type u} {E : Type v} {R : Type w}
    (effect : M → E) (mechanism : M → R)
    (a b : M) (he : effect a = effect b) (hn : mechanism a ≠ mechanism b) :
    ¬ Determines effect mechanism :=
  fun h => hn (h he)

inductive Direction | ab | ba

/-- Unforced outcomes in both models are A=B=u, with identical paired records. -/
def passive (_ : Direction) (u : Bool) : Bool × Bool := (u,u)

/-- Force A := x, leave the other equation fixed, and inspect B. -/
def forceA : Direction → Bool → Bool → Bool
  | .ab, _, x => x
  | .ba, u, _ => u

theorem passiveDoesNotOrient (u : Bool) : passive .ab u = passive .ba u := rfl

theorem interventionalDifference : forceA .ab false true ≠ forceA .ba false true :=
  Bool.noConfusion

theorem passiveSummaryFailsToDetermineIntervention :
    ¬ Determines (fun d => passive d) (fun d => forceA d false true) := by
  intro h
  exact interventionalDifference (@h Direction.ab Direction.ba rfl)

inductive Wiring | direct | viaRelay

def readAllowed (_ : Wiring) (x : Bool) : Bool := x
def readWithRelayClamp : Wiring → Bool → Bool
  | .direct, x => x
  | .viaRelay, _ => false

theorem namedInterventionsAgree (x : Bool) :
    readAllowed .direct x = readAllowed .viaRelay x := rfl

theorem clampSeparatesWiring :
    readWithRelayClamp .direct true ≠ readWithRelayClamp .viaRelay true :=
  Bool.noConfusion

#print axioms weakest_positive_guarantee
#print axioms no_refinement_of_effect_alone_recovers_mechanism
#print axioms passiveSummaryFailsToDetermineIntervention
#print axioms clampSeparatesWiring

end EffectIdentification0608
