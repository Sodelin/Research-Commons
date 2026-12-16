import KO
import BG
namespace BlindB9T5
open Tree
open BlindK7Q3 (Term Word value join)
def readT : Tree → Term
| e => .Z
| S t => .S (readT t)
| P a b => .A (readT a) (readT b)
def draw : Word → Tree
| .Z => e
| .S w => S (draw w)
theorem traceEq {a b} (p : J a b) : value (readT a) = value (readT b) := by
  induction p with
  | r1 | r2 | r5 => rfl
  | r3 _ h => exact congrArg Word.S h
  | r4 _ _ h k => exact h.trans k
  | r6 _ h => exact h.symm
  | r7 _ _ h k => simp only [readT,value,h,k]
theorem restore {a} (h : Tally a) : draw (value (readT a)) = a := by
  induction h with
  | z => rfl
  | s _ h => exact congrArg S h
theorem reflectT (a) : J a (draw (value (readT a))) := by
  obtain ⟨u,h,p⟩ := normalize a
  rw [traceEq p,restore h]; exact p
theorem bridge (a b) : J a b ↔ BlindK7Q3.J (readT a) (readT b) := by
  rw [BlindK7Q3.classify]
  refine ⟨traceEq,fun h => .r4 (reflectT a) (.r6 ?_)⟩
  rw [h]; exact reflectT _
theorem spellEq (w) : readT (draw w) = BlindK7Q3.Open.spell w := by
  induction w with
  | Z => rfl
  | S _ ih => exact congrArg Term.S ih
def fill (ρ : Nat → Word) : Open.T → Tree
| .e => e
| .X i => draw (ρ i)
| .S a => S (fill ρ a)
| .P a b => P (fill ρ a) (fill ρ b)
theorem transport (ρ t) : readT (fill ρ t) = BlindK7Q3.Open.subst ρ t := by
  induction t with
  | e => rfl
  | X i => exact spellEq _
  | S _ h => exact congrArg Term.S h
  | P _ _ h k => rw [fill,readT,h,k]; rfl
open BlindK7Q3.Open (atoms)
theorem universal (a b) : (∀ ρ, J (fill ρ a) (fill ρ b)) ↔ (atoms a).Perm (atoms b) := by
  rw [←BlindK7Q3.Open.criterion]
  unfold BlindK7Q3.Open.Valid
  simp only [bridge,transport]
#check bridge
#print axioms bridge
#check universal
#print axioms universal
end BlindB9T5
