import TruncatedSquare
import CanonicalSecantAway
set_option autoImplicit false
namespace TruncatedValueControl
open ModulusZone (Value)
open MovingWindow (atom)
open FiniteIntervalBounds (Bounded bounded_mul)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
variable {a b : Value}

theorem value_bound (a b : Value) : ∃ M : Int, 0<M ∧ ∀ x, InWindow x a b → Bounded M (TruncatedSquare.val x) := by
  obtain ⟨M,hm,s⟩ := CubicTiltFTC.major a b
  have hh : 0<M*M := mulPos hm hm
  refine ⟨M*M,hh,fun x hx => ?_⟩
  unfold TruncatedSquare.val
  by_cases p : 0<x.v
  · rw [if_pos p]
    exact bounded_mul (weak hm) (weak hm) (s x hx) (s x hx)
  rw [if_neg p]
  dsimp only [Bounded,WindowSlope.le,atom]
  rw [timesComm (-(M*M)) 1,timesComm (M*M) 1,Int.one_mul,Int.one_mul,zeroTimes]
  have k := negOrder (weak hh)
  rw [Int.neg_zero] at k
  exact ⟨k,weak hh⟩

theorem control (q : CompletedPacket.ValueMod TruncatedSquare.val a b) :
    NamedQuotient.Controlled TruncatedSquare.val a b := by
  obtain ⟨M,hM,bnd⟩ := value_bound a b
  refine ⟨⟨M,hM,fun x _ hx _ => bnd x hx⟩,?_⟩
  intro j hj
  obtain ⟨k,hk,t⟩ := q j hj
  exact ⟨k,hk,fun x _ y _ hx _ hy _ e _ => t x y hx hy e⟩

#print axioms value_bound
#print axioms control
end TruncatedValueControl
