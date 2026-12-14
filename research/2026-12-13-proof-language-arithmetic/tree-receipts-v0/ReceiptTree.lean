import Init
set_option autoImplicit false
namespace ReceiptTree
universe u
inductive Tree (α : Type u) where
  | leaf : List α → Tree α
  | fork : List α → Tree α → Tree α → Tree α

def keep {α : Type u} (edge : α → α → Bool) : Tree α → List α
  | .leaf rows => rows
  | .fork rows l r =>
    let ls := keep edge l
    let rs := keep edge r
    rows.filter (fun a => ls.any (edge a) && rs.any (edge a))

def feasible {α : Type u} (edge : α → α → Bool) : Tree α → α → Prop
  | .leaf rows, a => a ∈ rows
  | .fork rows l r, a =>
    a ∈ rows ∧
    (∃ b, feasible edge l b ∧ edge a b = true) ∧
    (∃ c, feasible edge r c ∧ edge a c = true)

theorem keep_exact {α : Type u} (edge : α → α → Bool) (t : Tree α) (a : α) :
    a ∈ keep edge t ↔ feasible edge t a := by
  induction t generalizing a with
  | leaf rows => rfl
  | fork rows l r hl hr =>
    simp only [keep, feasible, List.mem_filter, Bool.and_eq_true, List.any_eq_true, hl, hr]

theorem root_exact {α : Type u} (edge : α → α → Bool) (t : Tree α) :
    (keep edge t).isEmpty = false ↔ ∃ a, feasible edge t a := by
  constructor
  · intro h
    cases g : keep edge t with
    | nil => simp [g] at h
    | cons a as =>
      exact ⟨a, (keep_exact edge t a).mp (by simp [g])⟩
  · rintro ⟨a, ha⟩
    have h := (keep_exact edge t a).mpr ha
    cases g : keep edge t with
    | nil => simp [g] at h
    | cons b bs => rfl

def matchBit (x y : Bool) : Bool := x == y
def feasibleExample : Tree Bool :=
  .fork [false, true] (.leaf [true]) (.fork [true, false] (.leaf [true]) (.leaf [true]))
def badExample : Tree Bool :=
  .fork [false, true] (.leaf [true]) (.leaf [false])

theorem feasible_example : keep matchBit feasibleExample = [true] := by decide
theorem bad_example : keep matchBit badExample = [] := by decide

#print axioms keep_exact
#print axioms root_exact
#print axioms feasible_example
#print axioms bad_example
end ReceiptTree
