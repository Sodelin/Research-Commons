import WindowPacket
set_option autoImplicit false
namespace FiniteGuardReadout
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open RationalProgram (Away)
open MovingWindow (atom)
open WindowOscillation (InWindow)

theorem above {l y : Value} (pos : 0<l.v) (bound : le l y) :
    Away l.d y := by
  have h := rightScale y.pos (show 1≤l.v from pos)
  rw [Int.one_mul] at h
  left
  rw [timesComm l.d]
  exact tri h bound

theorem below {u y : Value} (neg : 0< -u.v) (bound : le y u) :
    Away u.d y := by
  have h := rightScale y.pos (show 1≤ -u.v from neg)
  rw [Int.one_mul,RationalProgram.nt] at h
  right
  rw [timesNeg,timesComm u.d]
  exact tri h (negOrder bound)

theorem window (F : Value → Value) {a b l u : Value}
    (h : (0<l.v ∧ (∀ x, InWindow x a b → le l (F x))) ∨
         (0< -u.v ∧ (∀ x, InWindow x a b → le (F x) u))) :
    ∃ n : Int, 0<n ∧ ∀ x, InWindow x a b → Away n (F x) := by
  rcases h with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨l.d,l.pos,fun x hx => above p (q x hx)⟩
  exact ⟨u.d,u.pos,fun x hx => below p (q x hx)⟩

#print axioms above
#print axioms below
#print axioms window
end FiniteGuardReadout
