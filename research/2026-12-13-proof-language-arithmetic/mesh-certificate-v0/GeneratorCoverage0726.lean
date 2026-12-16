namespace GeneratorCoverage0726
variable {X O : Type} {arity : O → Nat}

inductive Built (seed : X → Prop) (op : (o : O) → (Fin (arity o) → X) → X) : X → Prop where
  | start {x} : seed x → Built seed op x
  | compose (o) (xs : Fin (arity o) → X) :
      ((i : Fin (arity o)) → Built seed op (xs i)) → Built seed op (op o xs)

theorem propagate
    (seed : X → Prop) (op : (o : O) → (Fin (arity o) → X) → X) (claim : X → Prop)
    (initial : ∀ x, seed x → claim x)
    (closed : ∀ o xs, ((i : Fin (arity o)) → claim (xs i)) → claim (op o xs)) :
    ∀ x, Built seed op x → claim x := by
  intro x h
  induction h with
  | start hs => exact initial _ hs
  | compose o xs _ ih => exact closed o xs ih

theorem finite_coverage {n : Nat} (tests : Fin n → X)
    (op : (o : O) → (Fin (arity o) → X) → X) (claim : X → Prop)
    (closed : ∀ o xs, ((i : Fin (arity o)) → claim (xs i)) → claim (op o xs)) :
    (∀ i, claim (tests i)) ↔
    (∀ x, Built (fun x => ∃ i, tests i = x) op x → claim x) := by
  constructor
  · intro h
    apply propagate _ op claim _ closed
    intro x hx
    obtain ⟨i, rfl⟩ := hx
    exact h i
  · intro h i
    exact h (tests i) (.start ⟨i,rfl⟩)

theorem finite_models {n : Nat} {Y : Type} (tests : Fin n → X)
    (op : (o : O) → (Fin (arity o) → X) → X)
    (targetOp : (o : O) → (Fin (arity o) → Y) → Y)
    (ext : ∀ o a b, (∀ i, a i = b i) → targetOp o a = targetOp o b)
    (f g : X → Y)
    (hf : ∀ o xs, f (op o xs) = targetOp o (fun i => f (xs i)))
    (hg : ∀ o xs, g (op o xs) = targetOp o (fun i => g (xs i))) :
    (∀ i, f (tests i) = g (tests i)) ↔
    (∀ x, Built (fun x => ∃ i, tests i = x) op x → f x = g x) :=
  finite_coverage tests op (fun x => f x = g x)
    (fun o xs h => (hf o xs).trans ((ext o _ _ h).trans (hg o xs).symm))

#print axioms propagate
#print axioms finite_coverage
#print axioms finite_models
end GeneratorCoverage0726

namespace GeneratorCoverage0726
theorem multiplication_needs_more :
    (0:Nat)^2 = 0 ∧ (1:Nat)^2 = 1 ∧ (2:Nat)^2 ≠ 2 :=
  ⟨rfl,rfl,by decide⟩
#print axioms multiplication_needs_more
end GeneratorCoverage0726
