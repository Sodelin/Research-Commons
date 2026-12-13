import Init
namespace Passing
/-- Arbitrary atoms; arrows are the only connective. -/
inductive Form where
  | atom (a : Bool)
  | arr (u v : Form)
open Form
local infixr:60 " ⟶ " => arr
def KForm (a b : Form) : Form := a ⟶ b ⟶ a
def SForm (a b c : Form) : Form := (a ⟶ b ⟶ c) ⟶ (a ⟶ b) ⟶ a ⟶ c

/-- k/s indicate exactly which primitive proof families are allowed. -/
inductive Deriv (k s : Bool) : Form → Type where
  | I (a : Form) : Deriv k s (a ⟶ a)
  | K (hk : k=true) (a b : Form) : Deriv k s (KForm a b)
  | S (hs : s=true) (a b c : Form) : Deriv k s (SForm a b c)
  | app {a b : Form} : Deriv k s (a ⟶ b) → Deriv k s a → Deriv k s b

inductive V where
  | lo | mid | hi
  deriving DecidableEq

def eval (imp : V→V→V) (v : Bool→V) : Form→V
  | .atom a => v a
  | .arr a b => imp (eval imp v a) (eval imp v b)

theorem sound {k s : Bool} {a : Form} (d : Deriv k s a)
    (imp : V→V→V) (ok : V→Prop) (v : Bool→V)
    (hi : ∀ x, ok (imp x x))
    (hk : k=true → ∀ x y, ok (imp x (imp y x)))
    (hs : s=true → ∀ x y z, ok (imp (imp x (imp y z)) (imp (imp x y) (imp x z))))
    (ha : ∀ x y, ok (imp x y) → ok x → ok y) :
    ok (eval imp v a) := by
  induction d with
  | I a => exact hi _
  | K h a b => exact hk h _ _
  | S h a b c => exact hs h _ _ _
  | app _ _ hf hx => exact ha _ _ hf hx

/-- This test interpretation allows weakening but rejects copying. -/
def weakImp : V → V → V
  | .lo, _ => .hi
  | .mid, .lo => .mid
  | .mid, _ => .hi
  | .hi, y => y
abbrev weakOK (x : V) : Prop := x=V.hi
theorem weak_i : ∀ x, weakOK (weakImp x x) := by intro x; cases x <;> decide
theorem weak_k : ∀ x y, weakOK (weakImp x (weakImp y x)) := by
  intro x y; cases x <;> cases y <;> decide
theorem weak_app : ∀ x y, weakOK (weakImp x y) → weakOK x → weakOK y := by
  intro x y; cases x <;> cases y <;> decide

/-- This other test interpretation allows sharing but rejects weakening. -/
def shareImp : V → V → V
  | .lo, _ => .hi
  | .mid, y => y
  | .hi, .hi => .hi
  | .hi, _ => .lo
abbrev shareOK (x : V) : Prop := x≠V.lo
theorem share_i : ∀ x, shareOK (shareImp x x) := by intro x; cases x <;> decide
theorem share_s : ∀ x y z,
    shareOK (shareImp (shareImp x (shareImp y z)) (shareImp (shareImp x y) (shareImp x z))) := by
  intro x y z; cases x <;> cases y <;> cases z <;> decide
theorem share_app : ∀ x y, shareOK (shareImp x y) → shareOK x → shareOK y := by
  intro x y; cases x <;> cases y <;> decide

def Vw (a : Bool) : V := if a then .mid else .lo
def Vs (a : Bool) : V := if a then .mid else .hi

theorem no_sharing_from_passing_and_discarding :
    ¬ Nonempty (Deriv true false (SForm (.atom true) (.atom true) (.atom false))) := by
  rintro ⟨d⟩
  have h := sound d weakImp weakOK Vw weak_i (fun _ => weak_k)
    (fun e => by cases e) weak_app
  exact (by decide : ¬ weakOK (eval weakImp Vw (SForm (.atom true) (.atom true) (.atom false)))) h

theorem no_discarding_from_passing_and_sharing :
    ¬ Nonempty (Deriv false true (KForm (.atom true) (.atom false))) := by
  rintro ⟨d⟩
  have h := sound d shareImp shareOK Vs share_i (fun e => by cases e)
    (fun _ => share_s) share_app
  exact (by decide : ¬ shareOK (eval shareImp Vs (KForm (.atom true) (.atom false)))) h

#print axioms sound
#print axioms no_sharing_from_passing_and_discarding
#print axioms no_discarding_from_passing_and_sharing
end Passing
