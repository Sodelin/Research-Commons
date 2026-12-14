import Init

namespace TacticFreeGuarded

inductive Result (E A : Type) where
  | stopped : E → Result E A
  | made : A → Result E A

def bind {E A B : Type} (r : Result E A) (k : A→Result E B) : Result E B :=
  match r with
  | .stopped reason => .stopped reason
  | .made a => k a

inductive Match {E F A B : Type} (why : E→F→Prop) (value : A→B→Prop) :
    Result E A → Result F B → Prop where
  | stop {e f} : why e f → Match why value (.stopped e) (.stopped f)
  | make {a b} : value a b → Match why value (.made a) (.made b)

def Respects {E F A B C D : Type} (why : E→F→Prop) (input : A→B→Prop)
    (output : C→D→Prop) (f : A→Result E C) (g : B→Result F D) : Prop :=
  ∀ a b, input a b → Match why output (f a) (g b)

/-- This is a dependent constructor match, not proof search or Eq of
    all internal states. The stopped branch never executes k or l. -/
theorem bind_match {E F A B C D : Type} {why : E→F→Prop} {before : A→B→Prop}
    {after : C→D→Prop} {u : Result E A} {v : Result F B}
    {k : A→Result E C} {l : B→Result F D} (h : Match why before u v)
    (continuation : Respects why before after k l) :
    Match why after (bind u k) (bind v l) :=
  match h with
  | .stop receipt => .stop receipt
  | .make receipt => continuation _ _ receipt

theorem compose_guarded {E F A B C D U V : Type} {why : E→F→Prop}
    {input : A→B→Prop} {middle : C→D→Prop} {output : U→V→Prop}
    {f : A→Result E C} {g : B→Result F D} {k : C→Result E U} {l : D→Result F V}
    (first : Respects why input middle f g)
    (second : Respects why middle output k l) :
    Respects why input output (fun a => bind (f a) k) (fun b => bind (g b) l) :=
  fun a b receipt => bind_match (first a b receipt) second

theorem bind_associates {E A B C : Type} (r : Result E A)
    (f : A→Result E B) (g : B→Result E C) :
    bind (bind r f) g = bind r (fun a => bind (f a) g) :=
  match r with
  | .stopped _ => rfl
  | .made _ => rfl

def SeenInAllAdmissibleContinuations {E F A B : Type} (why : E→F→Prop)
    (value : A→B→Prop) (u : Result E A) (v : Result F B) : Prop :=
  ∀ (C D : Type) (out : C→D→Prop) (k : A→Result E C) (l : B→Result F D),
    Respects why value out k l → Match why out (bind u k) (bind v l)

private theorem forget_identity {E F A B : Type} {why : E→F→Prop} {value : A→B→Prop}
    (u : Result E A) (v : Result F B) :
    Match why value (bind u Result.made) (bind v Result.made) → Match why value u v :=
  match u, v with
  | .stopped _, .stopped _ => fun h => h
  | .stopped _, .made _ => fun h => h
  | .made _, .stopped _ => fun h => h
  | .made _, .made _ => fun h => h

theorem contextual_iff {E F A B : Type} (why : E→F→Prop) (value : A→B→Prop)
    (u : Result E A) (v : Result F B) :
    SeenInAllAdmissibleContinuations why value u v ↔ Match why value u v :=
  Iff.intro
    (fun proof => forget_identity u v
      (proof A B value Result.made Result.made (fun _ _ receipt => .make receipt)))
    (fun proof _ _ _ _ _ hyp => bind_match proof hyp)

inductive Returned {E A : Type} : Result E A → A → Prop
  | yes (a : A) : Returned (.made a) a

def AgreeWhenBothReturn {E F A B : Type} (value : A→B→Prop)
    (u : Result E A) (v : Result F B) : Prop :=
  ∀ a b, Returned u a → Returned v b → value a b

inductive Signal : Bool→Bool→Prop
  | low : Signal false false
  | high : Signal true true

def retUnit (_ _ : Unit) : Prop := True

theorem success_only_is_not_contextual :
    AgreeWhenBothReturn retUnit (.stopped false) (.stopped true) ∧
    ¬ SeenInAllAdmissibleContinuations Signal retUnit (.stopped false) (.stopped true) :=
  ⟨(fun _ _ h _ => nomatch h),
    (fun h => match (contextual_iff Signal retUnit (.stopped false) (.stopped true)).mp h with
      | .stop badReason => nomatch badReason)⟩

#print axioms bind_match
#print axioms compose_guarded
#print axioms bind_associates
#print axioms contextual_iff
#print axioms success_only_is_not_contextual
end TacticFreeGuarded
