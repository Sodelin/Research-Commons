import Init

namespace UndoPass

/-- Mathematical observation interface. The object needs a match relation,
    not a built-in equality predicate or a quotient type. -/
structure Observer (A : Type) where
  rel : A → A → Prop
  self : ∀ a, rel a a
  reverse : ∀ {a b}, rel a b → rel b a
  join : ∀ {a b c}, rel a b → rel b c → rel a c

def Passes {A B : Type} (X : Observer A) (Y : Observer B) (f : A→B) : Prop :=
  ∀ ⦃x y⦄, X.rel x y → Y.rel (f x) (f y)

def Cancels {A B : Type} (X : Observer A) (Y : Observer B) (f : A→B) : Prop :=
  ∀ ⦃x y⦄, Y.rel (f x) (f y) → X.rel x y

/-- An inverse receipt identifies a candidate, not a unique representative. -/
def Behind {A B : Type} (Y : Observer B) (f : A→B) (observed : B) (candidate : A) : Prop :=
  Y.rel (f candidate) observed

def InverseUnique {A B : Type} (X : Observer A) (Y : Observer B) (f : A→B) : Prop :=
  ∀ ⦃out x y⦄, Behind Y f out x → Behind Y f out y → X.rel x y

theorem cancels_iff_inverse_unique {A B : Type} (X : Observer A) (Y : Observer B) (f : A→B) :
    Cancels X Y f ↔ InverseUnique X Y f :=
  ⟨fun cancel _ _ _ hx hy => cancel (Y.join hx (Y.reverse hy)),
    fun unique _ y h => unique (out:=f y) h (Y.self (f y))⟩

theorem cancel_compose {A B C : Type} {X : Observer A} {Y : Observer B} {Z : Observer C}
    {f : A→B} {g : B→C} (hf : Cancels X Y f) (hg : Cancels Y Z g) :
    Cancels X Z (fun x => g (f x)) :=
  fun _ _ h => hf (hg h)

/-- Only cancellation on the actual reachable image is needed at the second step. -/
theorem cancel_compose_on_reachable {A B C : Type}
    {X : Observer A} {Y : Observer B} {Z : Observer C}
    {f : A→B} {g : B→C} (legal : A→Prop)
    (hf : ∀ ⦃x y⦄, legal x → legal y → Y.rel (f x) (f y) → X.rel x y)
    (hg : ∀ ⦃x y⦄, legal x → legal y → Z.rel (g (f x)) (g (f y)) → Y.rel (f x) (f y)) :
    ∀ ⦃x y⦄, legal x → legal y → Z.rel (g (f x)) (g (f y)) → X.rel x y :=
  fun _ _ lx ly h => hf lx ly (hg lx ly h)

def Covers {A B : Type} (Y : Observer B) (f : A→B) : Prop :=
  ∀ out, ∃ x, Behind Y f out x

/-- Totality of the inverse relation is separate from cancellation. This
    theorem does not select an element from its Prop-valued existence. -/
theorem total_unique_graph_iff {A B : Type} (X : Observer A) (Y : Observer B) (f : A→B) :
    (∀ out, ∃ x, Behind Y f out x ∧
      (∀ y, Behind Y f out y → X.rel y x)) ↔ Cancels X Y f ∧ Covers Y f := by
  constructor
  · intro h
    refine ⟨(cancels_iff_inverse_unique X Y f).mpr ?_,?_⟩
    · intro out x y hx hy
      obtain ⟨a,_,all⟩ := h out
      exact X.join (all x hx) (X.reverse (all y hy))
    · intro out
      obtain ⟨x,hx,_⟩ := h out
      exact ⟨x,hx⟩
  · rintro ⟨cancel,cover⟩ out
    obtain ⟨x,hx⟩ := cover out
    exact ⟨x,hx,fun y hy => (cancels_iff_inverse_unique X Y f).mp cancel hy hx⟩

def LeftUndo {A B : Type} (X : Observer A) (f : A→B) (u : B→A) : Prop :=
  ∀ x, X.rel (u (f x)) x

def RightUndo {A B : Type} (Y : Observer B) (f : A→B) (u : B→A) : Prop :=
  ∀ y, Y.rel (f (u y)) y

theorem admissible_left_undo_cancels {A B : Type} {X : Observer A} {Y : Observer B}
    {f : A→B} {u : B→A} (admissible : Passes Y X u) (h : LeftUndo X f u) : Cancels X Y f :=
  fun x y step => X.join (X.reverse (h x)) (X.join (admissible step) (h y))

theorem right_receipt_and_cancel_make_undo {A B : Type} {X : Observer A} {Y : Observer B}
    {f : A→B} {u : B→A} (c : Cancels X Y f) (h : RightUndo Y f u) :
    Passes Y X u ∧ LeftUndo X f u := by
  exact ⟨fun x y step => c (Y.join (h x) (Y.join step (Y.reverse (h y)))),
    fun x => c (h (f x))⟩

inductive SameSignal : Bool → Bool → Prop
  | low : SameSignal false false
  | high : SameSignal true true

def signals : Observer Bool where
  rel := SameSignal
  self x := by cases x; exact .low; exact .high
  reverse h := by cases h; exact .low; exact .high
  join h g := by cases h; exact g; exact g

def visible : Observer (Bool × Bool) where
  rel x y := SameSignal x.1 y.1
  self x := signals.self x.1
  reverse h := signals.reverse h
  join h g := signals.join h g

def hide (x : Bool × Bool) : Bool × Bool := (false,x.1)
def unhide (x : Bool × Bool) : Bool × Bool := (x.2,false)

theorem observable_left_inverse_is_not_enough :
    Passes visible visible hide ∧ LeftUndo visible hide unhide ∧
      ¬ Passes visible visible unhide ∧ ¬ Cancels visible visible hide := by
  refine ⟨(fun _ _ _ => SameSignal.low), (fun x => signals.self x.1),?_,?_⟩
  · intro h
    have bad : SameSignal false true := h (x:=(false,false)) (y:=(false,true)) SameSignal.low
    cases bad
  · intro h
    have bad : SameSignal false true := h (x:=(false,false)) (y:=(true,false)) SameSignal.low
    cases bad

/-- The generator is observably nonfree: two uses match the identity,
    but its one-use action remains genuinely cancellable. -/
theorem nonfree_cancellation :
    (∀ x, signals.rel (Bool.not (Bool.not x)) x) ∧
    ¬ signals.rel (Bool.not false) false ∧
    Passes signals signals Bool.not ∧ Cancels signals signals Bool.not := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    cases x
    · exact .low
    · exact .high
  · intro h
    cases h
  · intro x y h
    cases h
    · exact .high
    · exact .low
  · intro x y h
    cases x <;> cases y <;> first | exact .low | exact .high | cases h

#print axioms cancels_iff_inverse_unique
#print axioms cancel_compose_on_reachable
#print axioms total_unique_graph_iff
#print axioms admissible_left_undo_cancels
#print axioms right_receipt_and_cancel_make_undo
#print axioms observable_left_inverse_is_not_enough
#print axioms nonfree_cancellation
end UndoPass
