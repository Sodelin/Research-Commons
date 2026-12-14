import Init
set_option autoImplicit false
namespace LeanReduction
theorem transportBelow {S I J : Type}
    (lt le : S → S → Prop) (lo : I → S) (lo' hi' : J → S)
    (compare : ∀ a b, lt a b ∨ le b a)
    (mixed : ∀ i j, le (lo i) (hi' j))
    (narrow : ∀ {a b}, lt a b → ∃ j, ¬ (le (lo' j) a ∧ le b (hi' j)))
    {p : S} (h : ∃ i, lt p (lo i)) : ∃ j, lt p (lo' j) :=
  h.elim (fun i hi =>
    (narrow hi).elim (fun j hj =>
      (compare p (lo' j)).elim (fun h' => ⟨j,h'⟩)
        (fun h' => False.elim (hj ⟨h',mixed i j⟩))))

inductive Chain {S : Type} (E : S → S → Prop) : S → S → Prop
  | point (p : S) : Chain E p p
  | link {p q r : S} : Chain E p q → E q r → Chain E p r

theorem endpoint {S : Type} (E B : S → S → Prop)
    (zero : ∀ p, B p p) (compose : ∀ {p q r}, B p q → E q r → B p r)
    {p q : S} (h : Chain E p q) : B p q :=
  Chain.rec (motive := fun q _ => B p q) (zero p)
    (fun _ edge ih => compose ih edge) h

#print axioms transportBelow
#print axioms endpoint
end LeanReduction
