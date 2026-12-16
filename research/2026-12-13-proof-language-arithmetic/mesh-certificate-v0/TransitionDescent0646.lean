namespace TransitionDescent0646

universe u v
variable {X : Type u} {Y : Type v}
def Compatible (p : X → Y) (f : X → X) : Prop :=
  ∀ x z, p x = p z → p (f x) = p (f z)

def ImageStep (p : X → Y) (f : X → X) (a b : Y) : Prop :=
  ∃ x, p x = a ∧ p (f x) = b

def Functional (S : Y → Y → Prop) : Prop :=
  ∀ a b c, S a b → S a c → b = c

theorem compatIffUniqueImageStep (p : X → Y) (f : X → X) :
    Compatible p f ↔ Functional (ImageStep p f) := by
  constructor
  · intro comp _ _ _ ⟨x,hxa,hxb⟩ ⟨z,hza,hzc⟩
    exact hxb.symm.trans ((comp x z (hxa.trans hza.symm)).trans hzc)
  · intro fn x z e
    exact fn (p x) (p (f x)) (p (f z)) ⟨x,rfl,rfl⟩ ⟨z,e.symm,rfl⟩

theorem compatible_list_replay {p : X → Y} {T : List (X → X)}
    (h : ∀ f, f ∈ T → Compatible p f) {x z : X} (eq : p x = p z) :
    p (T.foldl (fun x f => f x) x) = p (T.foldl (fun x f => f x) z) := by
  induction T generalizing x z with
  | nil => exact eq
  | cons f T ih =>
    apply ih
    · intro t next; exact h t (.tail f next)
    · exact h f (.head T) x z eq

def parity (x : Nat) : Bool := x % 2 == 1
def hail (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3 * x + 1

theorem parityNotCompatible : ¬ Compatible parity hail := by
  intro H
  have I := H 2 4 (by decide)
  have N : parity (hail 2) ≠ parity (hail 4) := by decide
  exact N I

#print axioms compatIffUniqueImageStep
#print axioms compatible_list_replay
#print axioms parityNotCompatible
end TransitionDescent0646
