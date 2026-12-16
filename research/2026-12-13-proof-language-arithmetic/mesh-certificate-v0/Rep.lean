import Bits
namespace BlindK7Q3.Open
open BlindB9T5.Open (T)
open BlindB9T5.Open.T
structure Model (α : Type) where
  z : α
  g : α
  op : α → α → α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  unit : ∀ a, op a z = a
namespace Model
variable {α : Type} (m : Model α)
def run (ρ : Nat → α) : T → α
| e => m.z
| X i => ρ i
| S t => m.op (run ρ t) m.g
| P a b => m.op (run ρ a) (run ρ b)
def liftW : Word → α
| .Z => m.z
| .S w => m.op (liftW w) m.g
theorem joinH (x y) : m.liftW (join x y) = m.op (m.liftW x) (m.liftW y) := by
  induction y with
  | Z => exact (m.unit _).symm
  | S _ ih => rw [join,liftW,ih,m.assoc]; rfl
theorem pos {a b} (p : D a b) (ρ) : m.run ρ a = m.run ρ b := by
  induction p with
  | r => rfl
  | sy _ h => exact h.symm
  | tr _ _ h k => exact h.trans k
  | su _ h => rw [run,run,h]
  | ctx _ _ h k => rw [run,run,h,k]
  | ass => exact m.assoc _ _ _
  | comm => exact m.comm _ _
  | id => exact m.unit _
  | inc => rw [run,run,run,run,m.comm m.z m.g,m.unit]
theorem map (ρ : Nat → Word) (a) : m.run (fun i => m.liftW (ρ i)) a = m.liftW (value (subst ρ a)) := by
  induction a with
  | e => rfl
  | X i => rw [run,subst,vs]
  | S _ h => rw [run,h]; rfl
  | P _ _ h k => rw [run,h,k,subst,value,joinH]
def Faithful := ∀ x y, m.liftW x = m.liftW y → x = y
theorem closedReflect : m.Faithful ↔ ∀ a b, m.liftW (value a) = m.liftW (value b) → J a b := by
  constructor
  · exact fun h a b k => (classify _ _).mpr (h _ _ k)
  · intro h x y k
    have q := h (spell x) (spell y)
    rw [vs,vs,classify,vs,vs] at q
    exact q k
def wordT : Word → T
| .Z => e
| .S w => S (wordT w)
theorem onW (ρ w) : m.run ρ (wordT w) = m.liftW w := by
  induction w with
  | Z => rfl
  | S _ h => rw [wordT,run,h]; rfl
theorem direct (ρ w) : value (subst ρ (wordT w)) = w := by
  induction w with
  | Z => rfl
  | S _ h => exact congrArg Word.S h
theorem openExact : m.Faithful ↔ ∀ a b, (∀ ρ, m.run ρ a = m.run ρ b) ↔ Valid a b := by
  constructor
  · intro h a b
    constructor
    · intro k ρ
      have q := k (fun i => m.liftW (ρ i))
      rw [map,map] at q
      exact (classify _ _).mpr (h _ _ q)
    · intro k; exact m.pos ((symbolic a b).mp k)
  · intro h x y k
    have p := (h (wordT x) (wordT y)).mp (fun ρ => (m.onW ρ x).trans (k.trans (m.onW ρ y).symm))
    have q := (classify _ _).mp (p (fun _ => .Z))
    rw [direct,direct] at q
    exact q
#check closedReflect
#print axioms closedReflect
#check openExact
#print axioms openExact
end Model
end BlindK7Q3.Open
