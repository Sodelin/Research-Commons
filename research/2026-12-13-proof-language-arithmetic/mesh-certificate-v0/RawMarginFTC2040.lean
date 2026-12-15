import RowSignReflection2035
import NormalizeStock2020
import RawPointFTC2020
set_option autoImplicit false
namespace CoefficientPole.RawMarginFTC
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients readPacket)
open AdjacentSplice (Same same_trans)
open WindowSlope (le)
open RationalProgram (Away)
open OrientedCut (neg)

def orient (reverse : Bool) (x : Value) : Value :=
  if reverse then neg x else x

theorem orient_away (reverse : Bool) (k : Int) (x : Value) :
    Away k (orient reverse x) ↔ Away k x := by
  cases reverse
  · exact Iff.rfl
  · change Away k (neg x) ↔ Away k x
    simp only [neg,Away,Int.neg_neg]
    exact or_comm

/-- One signed branch: pointwise positive lower bound on an oriented read of
    any exact rational encoding of the raw denominator. -/
theorem ordinaryAliased {p : Row} {a b : Value} {k : Int} (cs : List Value)
    (O : le a b) (K : 0<k) (reverse : Bool) (f : Value → Value)
    (E : ∀ x, Same (f x) (read p x))
    (H : ∀ x, PoleFixture.In a b x → (orient reverse (f x)).d ≤ k*(orient reverse (f x)).v) :
    RawPointFTC.Ordinary p a b cs := by
  apply QuotientPacket.ordinary cs _ O K
  intro x I
  exact SquarefreeGuardTransfer.same_away K (same_trans (E x) (readPacket p x).symm)
    ((orient_away reverse k (f x)).mp (.inl (H x I)))

theorem fromNormalized {p : Row} {a b : Value} {k : Int} (cs : List Value)
    (O : le a b) (K : 0<k) (reverse : Bool)
    (H : ∀ x, PoleFixture.In a b x →
      (orient reverse (read (NormalizeStock2020.normalize p) x)).d
        ≤ k*(orient reverse (read (NormalizeStock2020.normalize p) x)).v) :
    RawPointFTC.Ordinary p a b cs :=
  ordinaryAliased cs O K reverse (read (NormalizeStock2020.normalize p))
    (NormalizeStock2020.sameRead p) H

theorem fromReflected {p : Row} {a b : Value} {k : Int} (cs : List Value)
    (O : le a b) (K : 0<k)
    (H : ∀ x, PoleFixture.In a b x →
      (read (RowSignReflection.reflected (NormalizeStock2020.normalize p)) x).d
        ≤ k*(read (RowSignReflection.reflected (NormalizeStock2020.normalize p)) x).v) :
    RawPointFTC.Ordinary p a b cs := by
  apply fromNormalized cs O K true
  intro x I
  have J := H x I
  rw [RowSignReflection.read_eq] at J
  exact J

theorem noRoot {p : Row} {x : Value} {k : Int} (H : Away k (read p x)) :
    (read p x).v ≠ 0 := by
  intro Z
  have D := (read p x).pos
  rcases H with H|H
  · rw [Z,Int.mul_zero] at H
    exact (Int.not_le.mpr D) H
  · rw [Z,Int.neg_zero,Int.mul_zero] at H
    exact (Int.not_le.mpr D) H

#print axioms orient_away
#print axioms ordinaryAliased
#print axioms fromNormalized
#print axioms fromReflected
#print axioms noRoot
end CoefficientPole.RawMarginFTC
