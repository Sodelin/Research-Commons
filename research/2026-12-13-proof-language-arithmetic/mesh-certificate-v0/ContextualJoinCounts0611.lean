namespace ContextualJoinCounts0611
universe u
variable {B : Type u}
def count : List B → (B → Nat) → (B → Nat) → Nat
  | [], _, _ => 0
  | a :: rest, f, g => f a * g a + count rest f g
theorem equalSignatures_keepEveryJoin (f g : B → Nat) (h : ∀ a, f a = g a)
    (boundary : List B) (context : B → Nat) :
    count boundary f context = count boundary g context := by
  induction boundary with
  | nil => rfl
  | cons a rest ih =>
    change f a * context a + count rest f context =
      g a * context a + count rest g context
    rw [h a,ih]
theorem singletonJoinsRecoverSignature (f g : B → Nat)
    (h : ∀ (boundary : List B) (context : B → Nat),
      count boundary f context = count boundary g context) :
    ∀ a, f a = g a := by
  intro a
  have e := h [a] (fun _ => 1)
  change f a * 1 + 0 = g a * 1 + 0 at e
  rw [Nat.add_zero,Nat.add_zero,Nat.mul_one,Nat.mul_one] at e
  exact e
theorem exactContextualCountCriterion (f g : B → Nat) :
    (∀ a, f a = g a) ↔
      (∀ (boundary : List B) (context : B → Nat),
        count boundary f context = count boundary g context) :=
  ⟨equalSignatures_keepEveryJoin f g, singletonJoinsRecoverSignature f g⟩

def roster : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]
def equalVoice (b : Bool × Bool) : Nat := if b.1 == b.2 then 1 else 0
def opposedVoice (b : Bool × Bool) : Nat := if b.1 == b.2 then 0 else 1
def firstTest (x : Bool) (b : Bool × Bool) : Nat := if b.1 == x then 1 else 0
def secondTest (x : Bool) (b : Bool × Bool) : Nat := if b.2 == x then 1 else 0
theorem isolatedVoicesAgree (x : Bool) :
    count roster equalVoice (firstTest x) = count roster opposedVoice (firstTest x) ∧
    count roster equalVoice (secondTest x) = count roster opposedVoice (secondTest x) := by
  cases x <;> decide
theorem jointContextSeparates :
    count roster equalVoice equalVoice = 2 ∧ count roster opposedVoice equalVoice = 0 := by decide

#print axioms exactContextualCountCriterion
#print axioms isolatedVoicesAgree
#print axioms jointContextSeparates
end ContextualJoinCounts0611
