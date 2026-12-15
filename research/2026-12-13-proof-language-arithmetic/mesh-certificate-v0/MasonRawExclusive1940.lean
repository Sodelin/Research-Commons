import MasonRawFiniteDecision1940
import GuardRootExclusive1940
set_option autoImplicit false
namespace CoefficientPole.MasonRawExclusive
open ModulusZone (Value)
open WindowSlope (le)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGridRoot (BoundedRoot)
open RationalProgram (verify Tree)

def Guard (p : Row) (a b : Value) : Prop :=
  ∃ (n : Int) (s : Tree),
    verify a b s (.recip n (QuotientPacket.expression (MasonGuardPacket.coefficients p)))=true

/-- A raw exact rational polynomial has exactly one semantic outcome.
    An exact rational zero is a special represented zero, not a third
    semantic alternative. The witness packaging here is still in Prop. -/
theorem exactly_one (p : Row) {a b : Value} (ab : le a b) :
    (Guard p a b ∨ BoundedRoot a b (read p)) ∧
      ¬(Guard p a b ∧ BoundedRoot a b (read p)) := by
  constructor
  · rcases MasonRawFiniteDecision.window p ab with G|⟨x,I,Z⟩|R
    · exact .inl G
    · exact .inr (GuardRootExclusive.rational_is_represented I Z)
    exact .inr R
  · rintro ⟨⟨n,s,H⟩,R⟩
    exact (GuardRootExclusive.verify_excludes H).2 R

theorem guard_iff (p : Row) {a b : Value} (ab : le a b) :
    Guard p a b ↔ ¬BoundedRoot a b (read p) := by
  have Q := exactly_one p ab
  exact ⟨fun G R=>Q.2 ⟨G,R⟩,fun R=>Q.1.resolve_right R⟩

theorem root_iff (p : Row) {a b : Value} (ab : le a b) :
    BoundedRoot a b (read p) ↔ ¬Guard p a b := by
  have Q := exactly_one p ab
  exact ⟨fun R G=>Q.2 ⟨G,R⟩,fun G=>Q.1.resolve_left G⟩

#print axioms exactly_one
#print axioms guard_iff
#print axioms root_iff
end CoefficientPole.MasonRawExclusive
