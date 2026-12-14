import Init
set_option autoImplicit false
namespace RelationOnly
universe u
variable {Point : Type u}

def Inside (below : Point → Point → Prop) (lower upper point : Point) : Prop :=
  below lower point ∧ below point upper

def Cross (below : Point → Point → Prop) (a b c d : Point) : Prop :=
  below a d ∧ below c b

def Shared (below : Point → Point → Prop) (a b c d : Point) : Prop :=
  ∃ witness, Inside below a b witness ∧ Inside below c d witness

theorem crosses_of_shared (below : Point → Point → Prop)
    (compose : ∀ {first middle last}, below first middle → below middle last → below first last)
    {a b c d : Point} (inside : Shared below a b c d) : Cross below a b c d :=
  inside.elim (fun _ h => ⟨compose h.1.1 h.2.2, compose h.2.1 h.1.2⟩)

-- Only the two lower endpoints need to be comparable.
theorem shared_of_cross (below : Point → Point → Prop)
    {a b c d : Point} (self : ∀ place, below place place)
    (first : below a b) (second : below c d) (lowers : below a c ∨ below c a)
    (crossed : Cross below a b c d) : Shared below a b c d :=
  lowers.elim
    (fun h => ⟨c, ⟨h,crossed.2⟩, ⟨self c,second⟩⟩)
    (fun h => ⟨a, ⟨self a,first⟩, ⟨h,crossed.1⟩⟩)

-- An unfilled four-node diagram: every lower point is related to
-- every upper point, but there is no shared point in the two bands.
inductive Fork
  | firstLower | secondLower | firstUpper | secondUpper

def forkBelow : Fork → Fork → Prop
  | .firstLower, .secondLower => False
  | .secondLower, .firstLower => False
  | .firstLower, _ => True
  | .secondLower, _ => True
  | .firstUpper, .firstUpper => True
  | .secondUpper, .secondUpper => True
  | _, _ => False

theorem fork_cross :
    Cross forkBelow .firstLower .firstUpper .secondLower .secondUpper :=
  ⟨True.intro, True.intro⟩

theorem fork_no_shared :
    ¬ Shared forkBelow .firstLower .firstUpper .secondLower .secondUpper :=
  fun h => h.elim (fun p hp =>
    match p with
    | .firstLower => hp.2.1
    | .secondLower => hp.1.1
    | .firstUpper => hp.2.2
    | .secondUpper => hp.1.2)

#print axioms crosses_of_shared
#print axioms shared_of_cross
#print axioms fork_cross
#print axioms fork_no_shared
end RelationOnly
