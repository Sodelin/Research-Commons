import MasonAntichainFixed1735
set_option autoImplicit false
namespace CoefficientPole.MasonClassOrder
open MasonAntichain (select Transitive)
open MasonMaximalClasses (Maximal)

abbrev EqClass {a : Type} (drop : a→a→Bool) (p q : a) :=
  drop p q=true ∧ drop q p=true

abbrev Covers {a : Type} (drop : a→a→Bool) (xs ys : List a) :=
  ∀ p,p∈xs → ∃ q,q∈ys ∧ EqClass drop p q

theorem cover_check {a : Type} (drop : a→a→Bool) (F : ∀ p,drop p p=true)
    {xs ys : List a} (P : xs.Perm ys) : Covers drop xs ys :=
  fun p h=>⟨p,P.mem_iff.mp h,⟨F p,F p⟩⟩

/-- Maximal quotient classes depend only on mutual input class cover, not
    order, multiplicity, or spelling of the representative. -/
theorem selected_cover {a : Type} [DecidableEq a] (drop : a→a→Bool)
    (T : Transitive drop) (F : ∀ p,drop p p=true) {xs ys : List a}
    (L : Covers drop xs ys) (R : Covers drop ys xs) : Covers drop (select drop xs) (select drop ys) := by
  intro p P
  obtain ⟨q,Q,A,B⟩ := L p (MasonAntichain.subset drop xs p P)
  obtain ⟨r,S,C⟩ := MasonAntichain.cover drop T ys q Q
  have U : drop q r=true := by
    cases C with
    | inl eq => exact eq ▸ F q
    | inr eq => exact eq
  have V := T A U
  obtain ⟨s,J,D,E⟩ := R r (MasonAntichain.subset drop ys r S)
  have back := MasonMaximalClasses.maximal_retained drop T xs P s J (T V D)
  exact ⟨r,S,V,T D back⟩

theorem selected_iff {a : Type} [DecidableEq a] (drop : a→a→Bool)
    (T : Transitive drop) (F : ∀ p,drop p p=true) {xs ys : List a}
    (L : Covers drop xs ys) (R : Covers drop ys xs) :
    Covers drop (select drop xs) (select drop ys) ∧ Covers drop (select drop ys) (select drop xs) :=
  ⟨selected_cover drop T F L R,selected_cover drop T F R L⟩

theorem selected_unique {a : Type} [DecidableEq a] (drop : a→a→Bool)
    (T : Transitive drop) {xs : List a} {p r s : a}
    (R : r∈select drop xs) (S : s∈select drop xs)
    (A : EqClass drop p r) (B : EqClass drop p s) : r=s :=
  MasonMaximalClasses.representative_unique drop T xs R S A.2 B.1

theorem selected_perm {a : Type} [DecidableEq a] (drop : a→a→Bool)
    (T : Transitive drop) (F : ∀ p,drop p p=true) {xs ys : List a} (P : xs.Perm ys) :
    Covers drop (select drop xs) (select drop ys) ∧ Covers drop (select drop ys) (select drop xs) :=
  selected_iff drop T F (cover_check drop F P) (cover_check drop F P.symm)

#print axioms cover_check
#print axioms selected_cover
#print axioms selected_unique
#print axioms selected_perm
end CoefficientPole.MasonClassOrder
