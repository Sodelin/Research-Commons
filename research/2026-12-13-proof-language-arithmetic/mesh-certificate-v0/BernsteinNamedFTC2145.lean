import BernsteinLocalMarginNamed2145
import RawPointFTC2020
import QuotientRealEndpoint
set_option autoImplicit false
namespace CoefficientPole.BernsteinNamedFTC2145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open BernsteinLocalMargin2140 (NamedAway named_away_iff)
open WindowOscillation (InWindow)
open QuotientPacket (val slope)
open RealGrid (guess)

variable {p : Row} {a b : Value} {k : Int}

theorem transfer (K : 0<k) (H : NamedAway p a b k) :
    ∀ x, InWindow x a b → RationalProgram.Away k (FiniteHornerModulus.eval x (coefficients p)) :=
  fun x I => SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x).symm
    ((named_away_iff p a b k).mp H x I)

theorem ordinary (K : 0<k) (H : NamedAway p a b k) (AB : WindowSlope.le a b) (cs : List Value) :
    RawPointFTC.Ordinary p a b cs :=
  QuotientPacket.ordinary cs (coefficients p) AB K (transfer K H)

theorem completed (K : 0<k) (H : NamedAway p a b k) (cs : List Value)
    {X Y : CutHost.Point} (S : RealWindow.Span a b X Y) :
    NamedGraph.Agree (RealWindow.readings (slope cs (coefficients p)) a b X Y)
      (PrimitiveIncrement.difference
        (NamedQuotient.name a b (val cs (coefficients p)) (guess Y))
        (NamedQuotient.name a b (val cs (coefficients p)) (guess X))) :=
  NamedWindowTransfer.completed_quotient cs (coefficients p) K (transfer K H) S

theorem forward (K : 0<k) (H : NamedAway p a b k) (AB : CutAudit.lt a b) (cs : List Value) :
    RationalProgram.Result (slope cs (coefficients p)) a b :=
  QuotientMeshResult.result cs (coefficients p) AB K (transfer K H)

open RelationalTail (Lower Upper)
open RealWindow (Span readings)
open QuotientRealEndpoint (change)

theorem both (K : 0<k) (H : NamedAway p a b k) (AB : CutAudit.lt a b) (cs : List Value) :
    RationalProgram.Result (slope cs (coefficients p)) a b ∧
    ∀ X Y, Span a b X Y → ∀ q : Value,
      (Lower (readings (slope cs (coefficients p)) a b X Y) q ↔ Lower (change a b cs (coefficients p) X Y) q) ∧
      (Upper (readings (slope cs (coefficients p)) a b X Y) q ↔ Upper (change a b cs (coefficients p) X Y) q) :=
  ⟨forward K H AB cs,fun _ _ S q => QuotientRealEndpoint.endpoint cs (coefficients p) AB K (transfer K H) S q⟩

#print axioms both
#print axioms transfer
#print axioms ordinary
#print axioms completed
#print axioms forward
end CoefficientPole.BernsteinNamedFTC2145
