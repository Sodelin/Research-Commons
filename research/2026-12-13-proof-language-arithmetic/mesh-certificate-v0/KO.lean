import KG
import BO
import Std
namespace BlindK7Q3.Open
open BlindB9T5.Open (T)
open BlindB9T5.Open.T
def rank : Word → Nat
| .Z => 0
| .S w => rank w + 1
theorem inj {u v} (h : rank u = rank v) : u = v := by
  induction u generalizing v with
  | Z => cases v <;> simp_all [rank]
  | S a ih => cases v with
    | Z => contradiction
    | S b => exact congrArg Word.S (ih (Nat.succ.inj h))
theorem rjoin (x y) : rank (join x y) = rank x + rank y := by
  induction y with
  | Z => rfl
  | S _ h => exact congrArg Nat.succ h
def spell : Word → Term
| .Z => .Z
| .S w => .S (spell w)
theorem vs (x) : value (spell x) = x := by
  induction x with
  | Z => rfl
  | S _ ih => exact congrArg Word.S ih
def subst (ρ : Nat → Word) : T → Term
| e => .Z
| X i => spell (ρ i)
| S a => .S (subst ρ a)
| P a b => .A (subst ρ a) (subst ρ b)
def cost (ρ : Nat → Word) (a) := rank (value (subst ρ a))
theorem cp (ρ a b) : cost ρ (P a b) = cost ρ a + cost ρ b := rjoin _ _
def Valid (a b) := ∀ ρ, J (subst ρ a) (subst ρ b)
inductive D : T → T → Prop where
| r (a) : D a a
| sy {a b} : D a b → D b a
| tr {a b c} : D a b → D b c → D a c
| su {a b} : D a b → D (S a) (S b)
| ctx {a b c d} : D a b → D c d → D (P a c) (P b d)
| ass (a b c) : D (P (P a b) c) (P a (P b c))
| comm (a b) : D (P a b) (P b a)
| id (a) : D (P a e) a
| inc (a) : D (S a) (P a (S e))
theorem sound {a b} (p : D a b) : Valid a b := by
  intro ρ
  apply (classify _ _).mpr
  apply inj
  change cost ρ a = cost ρ b
  induction p with
  | r => rfl
  | sy _ h => exact h.symm
  | tr _ _ h k => exact h.trans k
  | su _ h => exact congrArg Nat.succ h
  | ctx _ _ h k => rw [cp,cp,h,k]
  | ass => simp only [cp,Nat.add_assoc]
  | comm => rw [cp,cp,Nat.add_comm]
  | id | inc => rfl
def atoms : T → List Nat
| e => []
| X i => [i+1]
| S a => 0 :: atoms a
| P a b => atoms a ++ atoms b
def atom : Nat → T
| 0 => S e
| i+1 => X i
def pack : List Nat → T
| [] => e
| i :: l => P (atom i) (pack l)
theorem glue (l r) : D (P (pack l) (pack r)) (pack (l ++ r)) := by
  induction l with
  | nil => exact .tr (.comm _ _) (.id _)
  | cons _ _ h => exact .tr (.ass _ _ _) (.ctx (.r _) h)
theorem flatten (a) : D a (pack (atoms a)) := by
  induction a with
  | e => exact .r _
  | X i => exact .sy (.id _)
  | S _ h => exact .tr (.inc _) (.tr (.comm _ _) (.ctx (.r _) h))
  | P _ _ h k => exact .tr (.ctx h k) (glue _ _)
theorem perm {l r : List Nat} (p : l.Perm r) : D (pack l) (pack r) := by
  induction p with
  | nil => exact .r _
  | cons _ _ h => exact .ctx (.r _) h
  | swap _ _ _ => exact .tr (.sy (.ass _ _ _)) (.tr (.ctx (.comm _ _) (.r _)) (.ass _ _ _))
  | trans _ _ h k => exact .tr h k
theorem complete {a b} (h : (atoms a).Perm (atoms b)) : D a b :=
  .tr (flatten a) (.tr (perm h) (.sy (flatten b)))
def probe (i j : Nat) : Word := if j+1 = i then .S .Z else .Z
theorem base (a) : cost (probe 0) a = (atoms a).count 0 := by
  induction a with
  | e => rfl
  | X i => simp [cost,subst,vs,probe,rank,atoms,List.count_cons]
  | S _ h => rw [atoms,List.count_cons,←h]; rfl
  | P _ _ h k => rw [cp,h,k,atoms,List.count_append]
theorem ping (i a) : cost (probe (i+1)) a = (atoms a).count 0 + (atoms a).count (i+1) := by
  induction a with
  | e => rfl
  | X j => by_cases h : j = i <;> simp [cost,subst,vs,probe,rank,atoms,List.count_cons,h]
  | S a h =>
    change cost _ a + 1 = _
    simp [atoms,List.count_cons,h]
    omega
  | P _ _ h k => rw [cp,h,k,atoms,List.count_append,List.count_append]; omega
theorem separate {a b} (h : ∀ i, cost (probe i) a = cost (probe i) b) : (atoms a).Perm (atoms b) := by
  apply List.perm_iff_count.mpr
  have z := h 0
  rw [base,base] at z
  intro i
  cases i with
  | zero => exact z
  | succ i =>
    have f := h (i+1)
    rw [ping,ping,z] at f
    exact Nat.add_left_cancel f
theorem criterion (a b) : Valid a b ↔ (atoms a).Perm (atoms b) := by
  constructor
  · intro h; exact separate fun i => congrArg rank ((classify _ _).mp (h (probe i)))
  · intro h; exact sound (complete h)
theorem symbolic (a b) : Valid a b ↔ D a b := ⟨fun h => complete ((criterion a b).mp h),sound⟩
def test (a b) : Decidable (Valid a b) := decidable_of_iff _ (criterion a b).symm
#check criterion
#print axioms criterion
#check symbolic
#print axioms symbolic
end BlindK7Q3.Open
