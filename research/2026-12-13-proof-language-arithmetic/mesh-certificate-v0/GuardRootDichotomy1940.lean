import GuardRootExclusive1940
set_option autoImplicit false
namespace CoefficientPole.GuardRootDichotomy
open ModulusZone (Value)
open WindowSlope (le)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open RationalProgram (verify Tree)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open MasonGridRoot (BoundedRoot)
open GuardRootExclusive (verify_excludes rational_is_represented)

def Guard (p : Row) (a b : Value) : Prop :=
  ∃ (n : Int) (s : Tree),
    verify a b s (.recip n (QuotientPacket.expression (coefficients p))) = true

theorem complete {p : Row} {a b : Value} (B : Basis p.num) (H : le a b) :
    Guard p a b ∨ BoundedRoot a b (read p) := by
  rcases FiniteSquarefreeDecision.window B H with G|⟨x,X,Z⟩|R
  · exact .inl G
  · exact .inr (rational_is_represented X Z)
  · exact .inr R

theorem excludes {p : Row} {a b : Value} :
    Guard p a b → ¬BoundedRoot a b (read p) := by
  rintro ⟨n,s,G⟩
  exact (verify_excludes G).2

theorem guard_iff {p : Row} {a b : Value} (B : Basis p.num) (H : le a b) :
    Guard p a b ↔ ¬BoundedRoot a b (read p) :=
  ⟨excludes,fun N => (complete B H).resolve_right N⟩

theorem root_iff {p : Row} {a b : Value} (B : Basis p.num) (H : le a b) :
    BoundedRoot a b (read p) ↔ ¬Guard p a b :=
  ⟨fun R G=>excludes G R,fun N => (complete B H).resolve_left N⟩

#print axioms complete
#print axioms guard_iff
#print axioms root_iff
end CoefficientPole.GuardRootDichotomy
