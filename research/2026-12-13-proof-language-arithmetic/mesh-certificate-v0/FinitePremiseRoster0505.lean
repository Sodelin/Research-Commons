import FinitePremiseCertificate0505
set_option autoImplicit false
namespace FinitePremiseRoster0505
open FinitePremiseCertificate0505 (Has Derives Closed)

universe u

mutual
  /-- A typed, inspectable proof tree and its ordered finite children.
      Duplicated premise positions keep their own children. -/
  inductive Tree {A : Type u} (Seed : A → Prop) (Rule : List A → A → Prop) :
      A → Type u where
    | seed {x} : Seed x → Tree Seed Rule x
    | step {p x} : Rule p x → Forest Seed Rule p → Tree Seed Rule x
  inductive Forest {A : Type u} (Seed : A → Prop) (Rule : List A → A → Prop) :
      List A → Type u where
    | nil : Forest Seed Rule []
    | cons {x p} : Tree Seed Rule x → Forest Seed Rule p → Forest Seed Rule (x::p)
end

mutual
  def eraseTree {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop} :
      {x : A} → Tree Seed Rule x → Derives Seed Rule x
    | _, .seed S => .seed S
    | _, .step R C => .step R (eraseForest C)
  def eraseForest {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop} :
      {p : List A} → Forest Seed Rule p → ∀ x, Has x p → Derives Seed Rule x
    | _, .nil, _, H => False.elim (List.not_mem_nil H)
    | _, .cons X Y, _, H => by
      cases H with
      | head => exact eraseTree X
      | tail _ H => exact eraseForest Y _ H
end

/-- Building a finite roster by explicit list recursion does not require
    choosing witnesses for an infinite family. Each child is eliminated
    only into the proposition of a nonempty finished roster. -/
theorem forestOfNonempty {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop}
    (p : List A) (H : ∀ x, Has x p → Nonempty (Tree Seed Rule x)) :
    Nonempty (Forest Seed Rule p) := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons a p IH =>
    obtain ⟨t⟩ := H a (.head p)
    obtain ⟨f⟩ := IH (fun x M => H x (.tail a M))
    exact ⟨.cons t f⟩

theorem fromDerives {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop}
    {x : A} (H : Derives Seed Rule x) : Nonempty (Tree Seed Rule x) := by
  induction H with
  | seed S => exact ⟨.seed S⟩
  | step R _ IH =>
    obtain ⟨F⟩ := forestOfNonempty _ IH
    exact ⟨.step R F⟩

/-- Positive structural certificate existence is exact; this is not a
    bound on search or a decision procedure for certificate existence. -/
theorem iffEveryClosed {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop}
    {x : A} : Nonempty (Tree Seed Rule x) ↔ ∀ C, Closed Seed Rule C → C x :=
  ⟨fun ⟨E⟩ => FinitePremiseCertificate0505.iffEveryClosed.mp (eraseTree E),
    fun H => fromDerives (FinitePremiseCertificate0505.iffEveryClosed.mpr H)⟩

#print axioms eraseTree
#print axioms fromDerives
#print axioms iffEveryClosed
end FinitePremiseRoster0505
