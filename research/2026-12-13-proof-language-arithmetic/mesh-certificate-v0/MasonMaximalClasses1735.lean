import MasonClauseAntichain1735
set_option autoImplicit false
namespace CoefficientPole.MasonMaximalClasses
open MasonAntichain (select Separated Transitive)

theorem separated_members {a : Type} {drop : a→a→Bool} {xs : List a}
    (H : xs.Pairwise (Separated drop)) {p q : a} (P : p∈xs) (Q : q∈xs) (N : p≠q) :
    Separated drop p q := by
  induction H with
  | nil => cases P
  | cons h t ih =>
    cases P with
    | head =>
      cases Q with
      | head => exact False.elim (N rfl)
      | tail _ Q => exact h _ Q
    | tail _ P =>
      cases Q with
      | head =>
        have U := h _ P
        exact ⟨U.2,U.1⟩
      | tail _ Q => exact ih P Q

abbrev Maximal {a : Type} (drop : a→a→Bool) (xs : List a) (p : a) :=
  ∀ q,q∈xs → drop p q=true → drop q p=true

theorem maximal_retained {a : Type} [DecidableEq a] (drop : a→a→Bool) (T : Transitive drop) (xs : List a)
    {p : a} (P : p∈select drop xs) : Maximal drop xs p := by
  intro q Q E
  obtain ⟨r,R,W⟩ := MasonAntichain.cover drop T xs q Q
  have H : drop p r=true := by
    cases W with
    | inl e => exact e ▸ E
    | inr e => exact T E e
  have pr : p=r := by
    by_cases f : p=r
    · exact f
    · cases ((separated_members (MasonAntichain.antichain drop xs) P R f).1).symm.trans H
  cases W with
  | inl e => exact (e.trans pr.symm).symm ▸ E
  | inr e => exact pr.symm ▸ e

theorem maximal_representative {a : Type} (drop : a→a→Bool) (T : Transitive drop)
    (F : ∀ x,drop x x=true) (xs : List a) {p : a} (P : p∈xs) (M : Maximal drop xs p) :
    ∃ r,r∈select drop xs ∧ drop p r=true ∧ drop r p=true := by
  obtain ⟨r,R,W⟩ := MasonAntichain.cover drop T xs p P
  have U : drop p r=true := by
    cases W with
    | inl e => exact e ▸ F p
    | inr e => exact e
  exact ⟨r,R,U,M r (MasonAntichain.subset drop xs r R) U⟩

theorem representative_unique {a : Type} [DecidableEq a] (drop : a→a→Bool) (T : Transitive drop)
    (xs : List a) {p r s : a} (R : r∈select drop xs) (S : s∈select drop xs)
    (A : drop r p=true) (B : drop p s=true) : r=s := by
  by_cases E : r=s
  · exact E
  · cases ((separated_members (MasonAntichain.antichain drop xs) R S E).1).symm.trans (T A B)

#print axioms separated_members
#print axioms maximal_retained
#print axioms maximal_representative
#print axioms representative_unique
end CoefficientPole.MasonMaximalClasses
