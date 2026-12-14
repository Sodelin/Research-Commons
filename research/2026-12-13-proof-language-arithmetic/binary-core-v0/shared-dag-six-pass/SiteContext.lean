import Init
namespace CompressedReplay

/-- The same finite script can be interpreted at different DAG sites. -/
def replay {Op A : Type} (step : Op→A→A) : List Op→A→A
  | [], a => a
  | op::rest, a => replay step rest (step op a)

def StageLaw {A B : Type} (R : A→B→Prop) (f : A→A) (g : B→B) : Prop :=
  ∀ a b, R a b → R (f a) (g b)

/-- Corresponding actions need only preserve the relation on this script.
    Neither equal seeds nor globally identical interpretations are assumed. -/
theorem replay_transport {Op A B : Type} (R : A→B→Prop)
    (left : Op→A→A) (right : Op→B→B) (code : List Op)
    (ok : ∀ op, op∈code → StageLaw R (left op) (right op)) :
    ∀ a b, R a b → R (replay left code a) (replay right code b) := by
  induction code with
  | nil => exact fun _ _ h => h
  | cons op rest ih =>
    intro a b h
    exact ih (fun q hq => ok q (.tail _ hq)) _ _ (ok op (.head _) a b h)

/-- A supplied adapter can transport a cached value, not just copy it. -/
theorem commuting_adapter {Op A B : Type} (left : Op→A→A) (right : Op→B→B)
    (code : List Op) (adapt : A→B)
    (ok : ∀ op, op∈code → ∀ a, adapt (left op a)=right op (adapt a)) (a : A) :
    adapt (replay left code a)=replay right code (adapt a) := by
  apply replay_transport (fun x y => adapt x=y) left right code _ a (adapt a) rfl
  intro op h x y xy
  cases xy
  exact ok op h x

/-- For several actual consumers, this is the exact observational boundary
    of a cached terminal, irrespective of its syntactic node identity. -/
def Interchangeable {B C : Type} (observe : C→C→Prop)
    (consumers : List (B→C)) (cached fresh : B) : Prop :=
  ∀ k, k∈consumers → observe (k cached) (k fresh)

theorem cache_from_relation {A B C : Type} {S : A→A→Prop} {M : B→B→Prop}
    {O : C→C→Prop} (run : A→B) (consumers : List (B→C))
    (runRespects : ∀ a b, S a b → M (run a) (run b))
    (usesRespect : ∀ k, k∈consumers → ∀ u v, M u v → O (k u) (k v))
    {a b : A} (seeds : S a b) :
    Interchangeable O consumers (run a) (run b) :=
  fun k mem => usesRespect k mem _ _ (runRespects a b seeds)

theorem cache_forces_relation {A B C : Type} {S : A→A→Prop} {M : B→B→Prop}
    {O : C→C→Prop} (run : A→B) (consumers : List (B→C))
    (runReflects : ∀ a b, M (run a) (run b) → S a b)
    (reflectingUse : ∃ k, k∈consumers ∧ ∀ u v, O (k u) (k v) → M u v)
    {a b : A} (safe : Interchangeable O consumers (run a) (run b)) : S a b := by
  obtain ⟨k,mem,reflects⟩ := reflectingUse
  exact runReflects a b (reflects _ _ (safe k mem))

theorem exact_guard_when_reflecting {A B C : Type} {S : A→A→Prop} {M : B→B→Prop}
    {O : C→C→Prop} (run : A→B) (consumers : List (B→C))
    (runBoth : ∀ a b, S a b ↔ M (run a) (run b))
    (usesRespect : ∀ k, k∈consumers → ∀ u v, M u v → O (k u) (k v))
    (reflectingUse : ∃ k, k∈consumers ∧ ∀ u v, O (k u) (k v) → M u v)
    (a b : A) : Interchangeable O consumers (run a) (run b) ↔ S a b :=
  ⟨cache_forces_relation run consumers (fun a b => (runBoth a b).mpr) reflectingUse,
   cache_from_relation run consumers (fun a b => (runBoth a b).mp) usesRespect⟩

inductive Signal : Bool→Bool→Prop
  | low : Signal false false
  | high : Signal true true

def flipStep (_ : Unit) : Bool→Bool := Bool.not
def idleStep (_ : Unit) : Bool→Bool := id

theorem same_node_not_same_terminal :
    ¬ Interchangeable Signal [id] (replay flipStep [()] false) (replay flipStep [()] true) := by
  intro safe
  have bad : Signal true false := safe id (.head _)
  cases bad

theorem same_seed_different_context_not_same_terminal :
    ¬ Interchangeable Signal [id] (replay flipStep [()] false) (replay idleStep [()] false) := by
  intro safe
  have bad : Signal true false := safe id (.head _)
  cases bad

theorem transported_terminal_works (code : List Unit) (a : Bool) :
    Bool.not (replay flipStep code a)=replay flipStep code (!a) := by
  exact commuting_adapter flipStep flipStep code Bool.not (fun _ _ _ => rfl) a

/-- A particular receiver can also mask a difference; matching upstream
    states is then sufficient, not necessary for that receiver. -/
theorem a_receiver_can_mask_the_difference :
    Interchangeable Signal [fun _ : Bool => false]
      (replay flipStep [()] false) (replay flipStep [()] true) := by
  intro k mem
  cases mem with
  | head => exact .low
  | tail _ h => cases h

#print axioms replay_transport
#print axioms commuting_adapter
#print axioms exact_guard_when_reflecting
#print axioms same_node_not_same_terminal
#print axioms same_seed_different_context_not_same_terminal
#print axioms transported_terminal_works
#print axioms a_receiver_can_mask_the_difference
end CompressedReplay
