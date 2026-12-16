import Init
set_option autoImplicit false
namespace CoefficientPole.FiniteCounterexample0510
universe u
variable {A : Type u}

/-- Search a supplied finite roster, returning the first candidate that
    passes the fitting test and fails the claim test. -/
def search (fit claim : A → Bool) : List A → Option A
  | [] => none
  | x::xs => if fit x then if claim x then search fit claim xs else some x
             else search fit claim xs

theorem found {fit claim : A → Bool} {xs : List A} {w : A} :
    search fit claim xs=some w → w∈xs ∧ fit w=true ∧ claim w=false := by
  induction xs with
  | nil => exact fun E => Option.noConfusion E
  | cons x tail I =>
    unfold search
    cases F : fit x with
    | false =>
      intro E
      obtain ⟨M,P,Q⟩ := I E
      exact ⟨.tail _ M,P,Q⟩
    | true =>
      cases C : claim x with
      | false =>
        intro E
        change some x=some w at E
        cases E
        exact ⟨.head _,F,C⟩
      | true =>
        intro E
        obtain ⟨M,P,Q⟩ := I E
        exact ⟨.tail _ M,P,Q⟩

theorem noneIff {fit claim : A → Bool} {xs : List A} :
    search fit claim xs=none ↔ ∀ x, x∈xs → fit x=true → claim x=true := by
  constructor
  · induction xs with
    | nil => exact fun _ _ M => False.elim (List.not_mem_nil M)
    | cons a tail I =>
      intro H x X F
      cases X with
      | head =>
        cases C : claim a with
        | true => rfl
        | false =>
          unfold search at H
          rw [F,C] at H
          exact Option.noConfusion H
      | tail _ X =>
        apply I _ x X F
        unfold search at H
        cases C : fit a with
        | false => rwa [C] at H
        | true =>
          cases D : claim a with
          | false =>
            rw [C,D] at H
            exact Option.noConfusion H
          | true => rwa [C,D] at H
  · intro F
    cases E : search fit claim xs with
    | none => rfl
    | some w =>
      obtain ⟨M,U,V⟩ := found E
      exact False.elim (Bool.noConfusion (V.symm.trans (F w M U)))

/-- No-hit forces a stable, decidable claim only on the supplied roster;
    a genuine exhaustiveness receipt gives the domain-wide version. -/
theorem globalOfCover {fit claim : A → Bool} {xs : List A}
    (Cover : ∀ x, fit x=true → x∈xs)
    (H : search fit claim xs=none) : ∀ x, fit x=true → claim x=true :=
  fun x E => noneIff.mp H x (Cover x E) E

def states : List Bool := [false,true]
def uninformative : Bool → Bool := fun _ => true
def revealing : Bool → Bool := id
def incompatible : Bool → Bool := fun s => s && !s
def wanted : Bool → Bool := id

theorem consistentButUnforced :
    uninformative true=true ∧ wanted true=true ∧
    search uninformative wanted states=some false ∧ uninformative false=true ∧ wanted false=false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem consistentAndForced :
    (∃ s, revealing s=true) ∧ search revealing wanted states=none ∧
    ∀ s, revealing s=true → wanted s=true :=
  ⟨⟨true,rfl⟩,rfl,fun _ s => s⟩

theorem incompatibleForcesVacuously :
    search incompatible wanted states=none ∧ (¬∃ s, incompatible s=true) :=
  ⟨rfl,by
    rintro ⟨s,H⟩
    cases s <;> exact Bool.noConfusion H⟩

#print axioms found
#print axioms noneIff
#print axioms globalOfCover
#print axioms consistentButUnforced
#print axioms consistentAndForced
#print axioms incompatibleForcesVacuously
end CoefficientPole.FiniteCounterexample0510

