import Lean

namespace ProofBridge

/-- A finite priority list of local replacements. -/
def patch {α β : Type} (base : α → β)
    (rules : List ((α → Bool) × (α → β))) (x : α) : β :=
  match rules with
  | [] => base x
  | (select, val) :: tail => if select x then val x else patch base tail x

theorem patch_eq_base {α β : Type} (base : α → β)
    (rules : List ((α → Bool) × (α → β))) (x : α)
    (h : ∀ rule ∈ rules, rule.1 x = false) : patch base rules x = base x := by
  induction rules with
  | nil => rfl
  | cons rule tail ih =>
    rcases rule with ⟨select, val⟩
    have hs := h (select, val) (by simp)
    change select x = false at hs
    simp only [patch, hs, Bool.false_eq_true, if_false]
    exact ih (fun r hr => h r (by simp [hr]))

theorem patch_eq_selected {α β : Type} (base : α → β)
    (pre post : List ((α → Bool) × (α → β))) (x : α)
    (select : α → Bool) (val : α → β)
    (hpre : ∀ rule ∈ pre, rule.1 x = false) (hs : select x = true) :
    patch base (pre ++ (select, val) :: post) x = val x := by
  induction pre with
  | nil => simp [patch, hs]
  | cons rule tail ih =>
    rcases rule with ⟨s, v⟩
    have h := hpre (s, v) (by simp)
    change s x = false at h
    simp only [List.cons_append, patch, h, Bool.false_eq_true, if_false]
    exact ih (fun r hr => hpre r (by simp [hr]))

end ProofBridge
