import SingleGridDecision1930
import FiniteGuardSamplingBoundary1840
set_option autoImplicit false
namespace CoefficientPole.SupportEndpointGate
open ModulusZone (Value)
open WindowSlope (le)
open PoleFixture (In)
open RationalProgram (eval Away verify Tree)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardPacket (coefficients readPacket)
open SupportScanBridge1920 (supportForm)
open SignedOrderCore (refl)

def outcome {p : Row} (B : Basis p.num) (a b : Value) : Prop :=
  (∃ (n : Int) (s : Tree), verify a b s (.recip n (QuotientPacket.expression (coefficients p)))=true) ∨
    (∃ x, In a b x ∧ (eval (QuotientPacket.expression (coefficients p)) x).v=0) ∨
    GridRootOutcome.Root (supportForm B)

theorem read_zero {p : Row} (B : Basis p.num) (x : Value) :
    (eval (supportForm B) x).v=0 ↔
      (eval (QuotientPacket.expression (coefficients p)) x).v=0 := by
  change (eval (QuotientPacket.expression (coefficients (support B))) x).v=0 ↔ _
  rw [QuotientPacket.expression_eval,QuotientPacket.expression_eval]
  exact MasonSupportZero.exactZeroAliases B (readPacket (support B) x) (readPacket p x)

/-- Rational endpoint zeros are decided directly. Otherwise produce
    one positive scale separating both endpoint values from zero. -/
theorem endpoints {p : Row} (B : Basis p.num) (a b : Value) :
    (eval (QuotientPacket.expression (coefficients p)) a).v=0 ∨
    (eval (QuotientPacket.expression (coefficients p)) b).v=0 ∨
    ∃ k : Int, 0<k ∧ Away k (eval (supportForm B) a) ∧ Away k (eval (supportForm B) b) := by
  by_cases A : (eval (supportForm B) a).v=0
  · exact .inl ((read_zero B a).mp A)
  by_cases C : (eval (supportForm B) b).v=0
  · exact .inr (.inl ((read_zero B b).mp C))
  have H : ∀ v, v ∈ [eval (supportForm B) a,eval (supportForm B) b] → v.v ≠ 0 := by
    intro v hv
    cases hv with
    | head => exact A
    | tail _ hv =>
      cases hv with
      | head => exact C
      | tail _ hv => exact False.elim (List.not_mem_nil hv)
  obtain ⟨k,hk,K⟩ := FiniteGuardSamplingBoundary.finite _ H
  exact .inr (.inr ⟨k,hk,K _ (.head _),K _ (.tail _ (.head _))⟩)

theorem dispatch {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    (interior : ∀ k : Int, 0<k → Away k (eval (supportForm B) a) →
      Away k (eval (supportForm B) b) → outcome B a b) : outcome B a b := by
  rcases endpoints B a b with A|C|⟨k,p,L,R⟩
  · exact .inr (.inl ⟨a,⟨refl _,ab⟩,A⟩)
  · exact .inr (.inl ⟨b,⟨ab,refl _⟩,C⟩)
  exact interior k p L R

#print axioms read_zero
#print axioms endpoints
#print axioms dispatch
end CoefficientPole.SupportEndpointGate
