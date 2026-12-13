import Init
namespace ScopedCertificate

/-- A query-specific search tree. Only the selected side of route is in scope.
    A test carries its own decidable receipt; there is no global decider. -/
inductive Plan {A : Type} (P : A → Prop) : Type
  | empty : Plan P
  | test (a : A) (decided : Decidable (P a)) : Plan P
  | either (left right : Plan P) : Plan P
  | route (takeRight : Bool) (left right : Plan P) : Plan P

inductive Offered {A : Type} {P : A → Prop} : Plan P → A → Prop
  | leaf {a : A} {d : Decidable (P a)} : Offered (.test a d) a
  | left {a : A} {l r : Plan P} : Offered l a → Offered (.either l r) a
  | right {a : A} {l r : Plan P} : Offered r a → Offered (.either l r) a
  | routeLeft {a : A} {l r : Plan P} : Offered l a → Offered (.route false l r) a
  | routeRight {a : A} {l r : Plan P} : Offered r a → Offered (.route true l r) a

def ScopedCover {A : Type} {P : A → Prop} (p : Plan P) : Prop :=
  ∃ a, Offered p a ∧ P a

inductive Report {A : Type} {P : A → Prop} (p : Plan P) : Type
  | hit (a : A) (origin : Offered p a) (valid : P a) : Report p
  | miss (absent : ∀ a, Offered p a → ¬P a) : Report p

def run {A : Type} {P : A → Prop} : (p : Plan P) → Report p
  | .empty => .miss (fun _ h => by cases h)
  | .test a (.isTrue h) => .hit a .leaf h
  | .test _ (.isFalse bad) => .miss (fun _ h => by cases h; exact bad)
  | .either l r =>
      match run l with
      | .hit a h ok => .hit a (.left h) ok
      | .miss noLeft =>
        match run r with
        | .hit a h ok => .hit a (.right h) ok
        | .miss noRight => .miss (fun a h => by
          cases h with
          | left hl => exact noLeft a hl
          | right hr => exact noRight a hr)
  | .route false l r =>
      match run l with
      | .hit a h ok => .hit a (.routeLeft h) ok
      | .miss no => .miss (fun a h => by cases h with | routeLeft hl => exact no a hl)
  | .route true l r =>
      match run r with
      | .hit a h ok => .hit a (.routeRight h) ok
      | .miss no => .miss (fun a h => by cases h with | routeRight hr => exact no a hr)

def recover {A : Type} {P : A → Prop} (p : Plan P) (cover : ScopedCover p) :
    {a : A // Offered p a ∧ P a} :=
  match run p with
  | .hit a h ok => ⟨a,h,ok⟩
  | .miss no => False.elim (by obtain ⟨a,h,ok⟩ := cover; exact no a h ok)

theorem exact_scoped_support {A : Type} {P : A → Prop} (p : Plan P) :
    ScopedCover p ↔ Nonempty {a : A // Offered p a ∧ P a} :=
  ⟨fun cover => ⟨recover p cover⟩, fun ⟨⟨a,h,ok⟩⟩ => ⟨a,h,ok⟩⟩

/-- One common function generated from all query-specific covered plans. -/
def scopedChooser {A B : Type} (R : A → B → Prop)
    (plans : ∀ b, Plan (fun a => R a b)) (covers : ∀ b, ScopedCover (plans b)) (b : B) :
    {a : A // R a b} :=
  let x := recover (plans b) (covers b)
  ⟨x.val,x.property.2⟩

inductive SameSignal : Bool → Bool → Prop
  | low : SameSignal false false
  | high : SameSignal true true

theorem same_refl (b : Bool) : SameSignal b b := by
  cases b
  · exact .low
  · exact .high

theorem cannot_match_complement (b : Bool) : ¬ SameSignal b (!b) := by
  intro h
  cases b <;> cases h

abbrev Stream := Nat → Bool
def Query (a b : Stream) : Prop := ∀ i, SameSignal (a i) (b i)

def streamPlan (b : Stream) : Plan (fun a => Query a b) :=
  .test b (.isTrue (fun i => same_refl (b i)))

theorem streamPlanCovered (b : Stream) : ScopedCover (streamPlan b) :=
  ⟨b,.leaf,fun i => same_refl (b i)⟩

def recoverStream : (b : Stream) → {a : Stream // Query a b} :=
  scopedChooser Query streamPlan streamPlanCovered

/-- Even coverage only up to pointwise Match defeats a single global roster. -/
theorem no_global_stream_enumeration (e : Nat→Stream) :
    ¬ (∀ b : Stream, ∃ i, Query (e i) b) := by
  intro cover
  let b : Stream := fun i => !(e i i)
  obtain ⟨i,hit⟩ := cover b
  exact cannot_match_complement (e i i) (hit i)

def hiddenWinner : Plan (fun b => SameSignal b true) :=
  .route false (.test false (.isFalse (by intro h; cases h))) (.test true (.isTrue .high))

/-- The ambient problem is solvable, but its supplied route hides the only hit. -/
theorem ambient_hit_not_enough :
    (∃ b, SameSignal b true) ∧ ¬ScopedCover hiddenWinner := by
  refine ⟨⟨true,.high⟩,?_⟩
  rintro ⟨b,origin,ok⟩
  cases origin with
  | routeLeft h => cases h; cases ok

def samplePlan : Plan (fun n : Nat => 9≤n) :=
  .either (.test 3 (isFalse (by decide)))
    (.route true (.test 4 (isFalse (by decide))) (.test 13 (isTrue (by decide))))

def nativeSample : Nat :=
  (recover samplePlan ⟨13,.right (.routeRight .leaf),by decide⟩).val

#eval nativeSample
#print axioms run
#print axioms scopedChooser
#print axioms no_global_stream_enumeration
#print axioms ambient_hit_not_enough
end ScopedCertificate
