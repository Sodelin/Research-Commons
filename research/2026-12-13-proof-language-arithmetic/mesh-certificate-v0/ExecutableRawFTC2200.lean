import ExecutableRawDecision1945
import BernsteinNamedFTC2145
set_option autoImplicit false
namespace CoefficientPole.ExecutableRawFTC2200
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open BernsteinLocalMargin2140 (NamedAway named_away_iff)
open RationalProgram (Tree Away)
open WindowSlope (le)
open PoleFixture (In)
open QuotientPacket (val slope)
open RealGrid (guess)
open ExecutableRawDecision (Result Cert run)

variable {p : Row} {a b : Value} {k : Int} {tree : Tree}

theorem decode (H : Cert p a b (.guard k tree)) :
    0<k ∧ (∀ x, In a b x → Away k (FiniteHornerModulus.eval x (coefficients p))) ∧
    NamedAway p a b k := by
  change RationalProgram.verify a b tree (.recip k (QuotientPacket.expression (coefficients p))) = true at H
  have B := RationalProgram.sound H
  obtain ⟨_,K,B⟩ := B
  have C : ∀ x, In a b x → Away k (FiniteHornerModulus.eval x (coefficients p)) := by
    intro x I
    simpa only [QuotientPacket.expression_eval] using B x I
  exact ⟨K,C,(named_away_iff p a b k).mpr
    (fun x I => SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x) (C x I))⟩

def Completed (p : Row) (a b : Value) (cs : List Value) : Prop :=
  ∀ X Y : CutHost.Point, RealWindow.Span a b X Y →
  NamedGraph.Agree (RealWindow.readings (slope cs (coefficients p)) a b X Y)
    (PrimitiveIncrement.difference
      (NamedQuotient.name a b (val cs (coefficients p)) (guess Y))
      (NamedQuotient.name a b (val cs (coefficients p)) (guess X)))

theorem guarded (O : le a b) (H : Cert p a b (.guard k tree)) :
    0<k ∧ NamedAway p a b k ∧ ∀ cs, RawPointFTC.Ordinary p a b cs ∧ Completed p a b cs := by
  obtain ⟨K,_,N⟩ := decode H
  exact ⟨K,N,fun cs => ⟨BernsteinNamedFTC2145.ordinary K N O cs,
    fun _ _ S => BernsteinNamedFTC2145.completed K N cs S⟩⟩

def Meaning (p : Row) (a b : Value) : Result → Prop
  | .guard k _ => 0<k ∧ NamedAway p a b k ∧
      ∀ cs, RawPointFTC.Ordinary p a b cs ∧ Completed p a b cs
  | .zero x => In a b x ∧ (read p x).v=0
  | .bracket _ _ => MasonGridRoot.BoundedRoot a b (read p)

theorem interpretation (p : Row) (a b : Value) (O : le a b) :
    Meaning p a b (run p a b O).val := by
  have H := (run p a b O).property
  cases E : (run p a b O).val with
  | guard k tree => exact guarded O (E ▸ H)
  | zero x => rw [E] at H; exact H
  | bracket x y => rw [E] at H; exact H

#print axioms ExecutableRawDecision.live
#print axioms ExecutableRawDecision.run
#print axioms decode
#print axioms guarded
#print axioms interpretation
end CoefficientPole.ExecutableRawFTC2200
