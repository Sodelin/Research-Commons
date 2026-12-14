import Lean
import BinaryFamily.ClockShapeMatch

namespace CheckedProduction

/-- The term grammar expands to the explicit, already audited theorem.
    Goal and premise elaboration still run; no lemma search is performed. -/
syntax "shape_match%(" term ", " term ", " term ")" : term

macro_rules
  | `(shape_match%($ha, $hb, $reading)) =>
      `(ClockShapeMatch.recover_match _ _ _ $ha $hb $reading)

syntax "audited_clock " term:max term:max term:max : tactic

macro_rules
  | `(tactic| audited_clock $ha $hb $reading) =>
      `(tactic| exact shape_match%($ha, $hb, $reading))

open FamilyBinary ClockShapeMatch ClockTower

theorem direct (plan : List Unit) (a b : Bin)
    (ha : Drained plan a) (hb : Drained plan b)
    (reading : SameReading (observe plan a) (observe plan b)) : SameState a b :=
  recover_match plan a b ha hb reading

theorem by_production (plan : List Unit) (a b : Bin)
    (ha : Drained plan a) (hb : Drained plan b)
    (reading : SameReading (observe plan a) (observe plan b)) : SameState a b :=
  shape_match%(ha, hb, reading)

theorem by_tactic_alias (plan : List Unit) (a b : Bin)
    (ha : Drained plan a) (hb : Drained plan b)
    (reading : SameReading (observe plan a) (observe plan b)) : SameState a b := by
  audited_clock ha hb reading

#print axioms by_production
#print axioms by_tactic_alias
end CheckedProduction
