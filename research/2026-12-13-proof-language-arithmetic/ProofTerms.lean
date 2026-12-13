import Init
namespace ProofTerms

/-- A term specifies what to do with any arrow and an input. No natural
    numbers are used in the object signature or in the operations below. -/
abbrev Program := (A : Type) → (A → A) → A → A

def zero : Program := fun _ _ x => x
def one : Program := fun _ f x => f x
def two : Program := fun _ f x => f (f x)
def three : Program := fun _ f x => f (f (f x))

def add (u v : Program) : Program := fun A f x => u A f (v A f x)
def mul (u v : Program) : Program := fun A f x => u A (v A f) x

def Same (u v : Program) : Prop := ∀ A f x, u A f x = v A f x

theorem one_add_two : Same (add one two) three := fun _ _ _ => rfl
theorem two_times_three (A : Type) (f : A → A) (x : A) :
    mul two three A f x = f (f (f (f (f (f x))))) := rfl

theorem add_zero_left (u : Program) : Same (add zero u) u := fun _ _ _ => rfl
theorem add_zero_right (u : Program) : Same (add u zero) u := fun _ _ _ => rfl
theorem add_assoc (u v w : Program) : Same (add (add u v) w) (add u (add v w)) :=
  fun _ _ _ => rfl
theorem mul_one_left (u : Program) : Same (mul one u) u := fun _ _ _ => rfl
theorem mul_one_right (u : Program) : Same (mul u one) u := fun _ _ _ => rfl
theorem mul_assoc (u v w : Program) : Same (mul (mul u v) w) (mul u (mul v w)) :=
  fun _ _ _ => rfl
theorem mul_add_left (u v w : Program) : Same (mul (add u v) w) (add (mul u w) (mul v w)) :=
  fun _ _ _ => rfl

/-- A separation test is a metatheoretic use of Bool, not part of Program. -/
theorem zero_ne_one : ¬ Same zero one := by
  intro h
  have hh := h Bool Bool.not false
  exact Bool.noConfusion hh

#print axioms one_add_two
#print axioms two_times_three
#print axioms add_assoc
#print axioms mul_assoc
#print axioms mul_add_left
#print axioms zero_ne_one
end ProofTerms
