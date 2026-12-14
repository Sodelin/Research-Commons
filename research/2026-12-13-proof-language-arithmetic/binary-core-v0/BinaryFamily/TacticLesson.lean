import BinaryFamily.ClockShapeMatch

namespace TacticLesson
open FamilyBinary ClockShapeMatch

theorem flipTwice (b : Bool) : (!(!b)) = b := by
  cases b
  · rfl
  · rfl

theorem flipTwiceDirect : (b : Bool) → (!(!b)) = b
  | false => Eq.refl false
  | true => Eq.refl true

theorem flipTwiceRec (b : Bool) : (!(!b)) = b :=
  Bool.rec (motive := fun b => (!(!b)) = b) (Eq.refl false) (Eq.refl true) b

/-- Same statement; this tactic proof creates equality transports
    because the hypotheses already depend on a and b. -/
theorem emptyPairCases (a b : Bin) (ha : IsEmpty a) (hb : IsEmpty b) :
    SameState a b := by
  cases a <;> cases b <;> first | exact True.intro | exact False.elim ha | exact False.elim hb

/-- The core proof uses an existing constructor-only rule with the same type. -/
theorem emptyPairTerm : (a b : Bin) → IsEmpty a → IsEmpty b → SameState a b :=
  empty_pair_match

#print axioms flipTwice
#print axioms flipTwiceDirect
#print axioms emptyPairCases
#print axioms emptyPairTerm
end TacticLesson
