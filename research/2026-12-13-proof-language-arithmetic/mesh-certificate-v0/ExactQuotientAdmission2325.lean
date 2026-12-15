import ExecutableRawFTC2200
import PolynomialDecisionNamed2200
set_option autoImplicit false
namespace CoefficientPole.ExactQuotientAdmission2325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open BernsteinLocalMargin2140 (NamedAway)
open PolynomialDecisionNamed2200 (NamedRoot)
open RationalProgram (Tree verify)
open WindowSlope (le)
open QuotientPacket (expression slope)
open RelationalTail (Lower Upper)
open RealWindow (Span readings)
open ExecutableRawDecision (Cert)

def Check (p : Row) (a b : Value) (k : Int) (T : Tree) : Prop :=
  verify a b T (.recip k (expression (coefficients p)))=true

inductive Outcome (p : Row) (a b : Value) where
  | admit (scale : Int) (tree : Tree) (cert : Check p a b scale tree)
  | reject (root : NamedRoot p a b)

/-- The branch is determined by the raw row alone, with no supplied guard. -/
def run (p : Row) (a b : Value) (O : le a b) : Outcome p a b :=
  match ExecutableRawDecision.run p a b O with
  | ⟨.guard k T,H⟩ => .admit k T H
  | ⟨.zero x,H⟩ => .reject (PolynomialDecisionNamed2200.exactZeroBridge p a b x O H.1 H.2)
  | ⟨.bracket _ _,H⟩ => .reject (PolynomialDecisionNamed2200.exactBoundedBridge p a b O H)

def Outcome.admitted {p : Row} {a b : Value} : Outcome p a b → Bool
  | .admit _ _ _ => true
  | .reject _ => false

theorem guardWindow {p : Row} {a b : Value} {k : Int} {T : Tree}
    (H : Check p a b k T) : 0<k ∧ NamedAway p a b k := by
  have E := ExecutableRawFTC2200.decode (p:=p) (a:=a) (b:=b) (k:=k) (tree:=T) H
  exact ⟨E.1,E.2.2⟩

theorem exactAdmission (p : Row) (a b : Value) (O : le a b) :
    (run p a b O).admitted=true ↔ ¬ NamedRoot p a b := by
  cases run p a b O with
  | admit k T H =>
    constructor
    · intro _
      exact (PolynomialDecisionNamed2200.exact p a b O).mpr
        ⟨k,(guardWindow H).1,(guardWindow H).2⟩
    · intro _
      rfl
  | reject R =>
    constructor
    · intro impossible
      cases impossible
    · intro N
      exact False.elim (N R)

def EndpointLaw (p : Row) (a b : Value) (ns : List Value) : Prop :=
  ∀ X Y, Span a b X Y → ∀ q : Value,
    (Lower (readings (slope ns (coefficients p)) a b X Y) q ↔
      Lower (QuotientRealEndpoint.change a b ns (coefficients p) X Y) q) ∧
    (Upper (readings (slope ns (coefficients p)) a b X Y) q ↔
      Upper (QuotientRealEndpoint.change a b ns (coefficients p) X Y) q)

theorem transfers {p : Row} {a b : Value} {k : Int} {T : Tree}
    (H : Check p a b k T) (O : le a b) :
    ∀ ns : List Value, RawPointFTC.Ordinary p a b ns ∧
      ExecutableRawFTC2200.Completed p a b ns ∧
      (CutAudit.lt a b → RationalProgram.Result (slope ns (coefficients p)) a b ∧
        EndpointLaw p a b ns) := by
  intro ns
  have E := ExecutableRawFTC2200.guarded (p:=p) (k:=k) (tree:=T) O H
  exact ⟨(E.2.2 ns).1,(E.2.2 ns).2,fun W => QuotientRealEndpoint.checked ns (coefficients p) W H⟩

theorem meaning (p : Row) (a b : Value) (O : le a b) :
    match run p a b O with
    | .admit k _ _ => 0<k ∧ NamedAway p a b k ∧
        ∀ ns : List Value, RawPointFTC.Ordinary p a b ns ∧
          ExecutableRawFTC2200.Completed p a b ns ∧
          (CutAudit.lt a b → RationalProgram.Result (slope ns (coefficients p)) a b ∧
            EndpointLaw p a b ns)
    | .reject _ => NamedRoot p a b ∧ ∀ k, 0<k → ¬ NamedAway p a b k := by
  cases run p a b O with
  | admit k T H => exact ⟨(guardWindow H).1,(guardWindow H).2,transfers H O⟩
  | reject R => exact ⟨R,fun k K A =>
      ((PolynomialDecisionNamed2200.exact p a b O).mpr ⟨k,K,A⟩) R⟩

#print axioms run
#print axioms exactAdmission
#print axioms transfers
#print axioms meaning
end CoefficientPole.ExactQuotientAdmission2325
