import MasonClausePrune1730
set_option autoImplicit false
namespace CoefficientPole.MasonAntichain
open MasonClausePrune (hit hit_witness)

def cull {a : Type} (drop : a→a→Bool) (p : a) : List a→List a
  | [] => []
  | q::qs => if drop q p then cull drop p qs else q::cull drop p qs

def select {a : Type} (drop : a→a→Bool) : List a→List a
  | [] => []
  | p::ps =>
    let T := select drop ps
    if hit drop p T then T else p::cull drop p T

abbrev Separated {a : Type} (drop : a→a→Bool) (p q : a) :=
  drop p q=false ∧ drop q p=false

abbrev Transitive {a : Type} (drop : a→a→Bool) :=
  ∀ {p q r}, drop p q=true → drop q r=true → drop p r=true

theorem cull_exact {a : Type} (drop : a→a→Bool) (p : a) (xs : List a) (q : a) :
    q∈cull drop p xs ↔ q∈xs ∧ drop q p=false := by
  induction xs with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨H,_⟩; cases H
  | cons r rs ih =>
    cases H : drop r p with
    | false =>
      rw [cull,H]
      constructor
      · intro E
        cases E with
        | head => exact ⟨.head _,H⟩
        | tail _ E => exact ⟨.tail _ (ih.mp E).1,(ih.mp E).2⟩
      · intro ⟨E,F⟩
        cases E with
        | head => exact .head _
        | tail _ E => exact .tail _ (ih.mpr ⟨E,F⟩)
    | true =>
      rw [cull,H]
      constructor
      · intro E
        exact ⟨.tail _ (ih.mp E).1,(ih.mp E).2⟩
      · intro ⟨E,F⟩
        cases E with
        | head => cases H.symm.trans F
        | tail _ E => exact ih.mpr ⟨E,F⟩

theorem hit_of_member {a : Type} (drop : a→a→Bool) (p q : a)
    (xs : List a) (F : drop p q=true) (I : q∈xs) : hit drop p xs=true := by
  induction I with
  | head => rw [hit,F]; rfl
  | tail x _ ih =>
    cases E : drop p x <;> rw [hit,E] <;> first | exact ih | rfl

private theorem miss_member {a : Type} (drop : a→a→Bool) (p q : a)
    (xs : List a) (H : hit drop p xs=false) (I : q∈xs) : drop p q=false := by
  cases E : drop p q with
  | false => rfl
  | true => cases H.symm.trans (hit_of_member drop p q xs E I)

theorem subset {a : Type} (drop : a→a→Bool) (xs : List a) :
    ∀ q,q∈select drop xs → q∈xs := by
  induction xs with
  | nil => exact fun _ h=>h
  | cons p ps ih =>
    intro q H
    cases E : hit drop p (select drop ps) with
    | true =>
      rw [select,E] at H
      exact .tail _ (ih q H)
    | false =>
      rw [select,E] at H
      cases H with
      | head => exact .head _
      | tail _ H => exact .tail _ (ih q ((cull_exact _ _ _ _).mp H).1)

theorem cover {a : Type} (drop : a→a→Bool) (T : Transitive drop) (xs : List a) :
    ∀ q,q∈xs → ∃ r,r∈select drop xs ∧ (q=r ∨ drop q r=true) := by
  induction xs with
  | nil => intro _ H; cases H
  | cons p ps ih =>
    intro q H
    cases E : hit drop p (select drop ps) with
    | true =>
      rw [select,E]
      cases H with
      | head =>
        obtain ⟨r,J,K⟩ := hit_witness drop p (select drop ps) E
        exact ⟨r,J,.inr K⟩
      | tail _ H => exact ih q H
    | false =>
      rw [select,E]
      cases H with
      | head => exact ⟨p,.head _,.inl rfl⟩
      | tail _ H =>
        obtain ⟨r,J,K⟩ := ih q H
        cases F : drop r p with
        | false => exact ⟨r,.tail _ ((cull_exact _ _ _ _).mpr ⟨J,F⟩),K⟩
        | true =>
          have W : drop q p=true := by
            cases K with
            | inl eq => exact eq.symm ▸ F
            | inr K => exact T K F
          exact ⟨p,.head _,.inr W⟩

theorem cull_pairwise {a : Type} (drop : a→a→Bool) (p : a)
    {xs : List a} (H : List.Pairwise (Separated drop) xs) :
    List.Pairwise (Separated drop) (cull drop p xs) := by
  induction H with
  | nil => exact .nil
  | @cons q qs h t ih =>
    cases E : drop q p with
    | true => rw [cull,E]; exact ih
    | false =>
      rw [cull,E]
      exact .cons (fun r I=>h r ((cull_exact _ _ _ _).mp I).1) ih

/-- No two retained original positions dominate one another in either
    direction. Equivalent inputs share a single selected representative. -/
theorem antichain {a : Type} (drop : a→a→Bool) (xs : List a) :
    List.Pairwise (Separated drop) (select drop xs) := by
  induction xs with
  | nil => exact .nil
  | cons p ps ih =>
    cases E : hit drop p (select drop ps) with
    | true => rw [select,E]; exact ih
    | false =>
      rw [select,E]
      apply List.Pairwise.cons _ (cull_pairwise drop p ih)
      intro q I
      have H := (cull_exact _ _ _ _).mp I
      exact ⟨miss_member _ _ _ _ E H.1,H.2⟩

#print axioms cull_exact
#print axioms subset
#print axioms cover
#print axioms antichain
end CoefficientPole.MasonAntichain
