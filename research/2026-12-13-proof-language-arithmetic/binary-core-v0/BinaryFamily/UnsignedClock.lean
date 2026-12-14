import BinaryFamily.Body

namespace BareClockDistinction

/-- These are compositions of an unnamed tick, not numerals provided to
    the clock. Nothing in the definitions is signed. -/
def twice {S : Type} (step : S → S) (s : S) : S := step (step s)
def thrice {S : Type} (step : S → S) (s : S) : S := step (twice step s)
def fiveTimes {S : Type} (step : S → S) (s : S) : S := twice step (thrice step s)

def Distinguishes {S : Type} (step : S → S) (seed : S) : Prop :=
  twice step seed ≠ thrice step seed ∧
  twice step seed ≠ fiveTimes step seed ∧
  thrice step seed ≠ fiveTimes step seed

def cycle4 (s : Fin 4) : Fin 4 :=
  if s=0 then 1 else if s=1 then 2 else if s=2 then 3 else 0

def table3 (a b c s : Fin 3) : Fin 3 :=
  if s=0 then a else if s=1 then b else c

theorem cycle4_exact : twice cycle4 0 = 2 ∧ thrice cycle4 0 = 3 ∧ fiveTimes cycle4 0 = 1 := by
  change (2 : Fin 4)=2 ∧ (3 : Fin 4)=3 ∧ (1 : Fin 4)=1
  exact ⟨rfl,rfl,rfl⟩

theorem cycle4_distinguishes : Distinguishes cycle4 0 := by
  unfold Distinguishes
  decide

theorem three_tables_fail :
    ∀ a b c seed : Fin 3, ¬ Distinguishes (table3 a b c) seed := by
  unfold Distinguishes
  decide

theorem any_three_states_fail (step : Fin 3 → Fin 3) (seed : Fin 3) :
    ¬ Distinguishes step seed := by
  have eq : step=table3 (step 0) (step 1) (step 2) := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 := by decide +revert
    rcases hi with rfl|rfl|rfl <;> simp [table3]
  rw [eq]
  exact three_tables_fail _ _ _ _

#print axioms cycle4_distinguishes
#print axioms any_three_states_fail
end BareClockDistinction

namespace FreeProofAction.UnsignedCancellation

def trim : Body → Body → Body × Body
  | .x, b => (.x,b)
  | .app a, .x => (.app a,.x)
  | .app a, .app b => trim a b

theorem trim_keeps_cross_meaning (a b : Body) :
    SignedEq a b (trim a b).1 (trim a b).2 := by
  induction a generalizing b with
  | x => cases b <;> rfl
  | app a ih =>
    cases b with
    | x => rfl
    | app b =>
      unfold SignedEq at *
      change .app (splice a (trim a b).2) = splice (trim a b).1 (.app b)
      rw [splice_right_app,ih b]

theorem trim_swaps (a b : Body) : trim b a = (trim a b).swap := by
  induction a generalizing b with
  | x => cases b <;> rfl
  | app a ih =>
    cases b with
    | x => rfl
    | app b => exact ih b

theorem trim_equal (a : Body) : trim a a = (.x,.x) := by
  induction a with
  | x => rfl
  | app a ih => exact ih

theorem trim_leaves_empty (a b : Body) : (trim a b).1 = .x ∨ (trim a b).2 = .x := by
  induction a generalizing b with
  | x => exact Or.inl rfl
  | app a ih =>
    cases b with
    | x => exact Or.inr rfl
    | app b => exact ih b

theorem swapping_can_change_meaning : ¬ SignedEq unit .x .x unit := by
  unfold SignedEq unit
  intro h
  cases h

#print axioms trim_keeps_cross_meaning
#print axioms trim_swaps
#print axioms trim_equal
#print axioms trim_leaves_empty
#print axioms swapping_can_change_meaning
end FreeProofAction.UnsignedCancellation
