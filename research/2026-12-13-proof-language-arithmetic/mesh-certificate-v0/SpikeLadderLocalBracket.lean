import SpikeLadderAnyBracket
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic












namespace IntervalReceipt
variable {c : Segment L} {a b : Nat} (r : c.IntervalReceipt a b)

def Local (a b : Nat) := {k : Nat // a<k ∧ k<b}

def padded (a b : Nat) (t : Local a b → Bool) (k : Nat) : Bool :=
  if h : a<k then
    if g : k<b then t ⟨k,h,g⟩ else true
  else false

include r in
theorem padded_sound (t : Local a b → Bool) (s : ∀ i, t i=true ↔ c.Wins i.val) :
    c.Check (padded a b t) := by
  intro k
  unfold padded
  by_cases p : a<k
  · rw [dif_pos p]
    by_cases q : k<b
    · rw [dif_pos q]
      exact s _
    rw [dif_neg q]
    exact ⟨fun _=>r.beyond_high (Nat.le_of_not_lt q),fun _=>rfl⟩
  rw [dif_neg p]
  exact ⟨fun z=>Bool.noConfusion z,fun w=>False.elim (r.through_low (Nat.le_of_not_lt p) w)⟩

def findLocal (t : Local a b → Bool) (s : ∀ i, t i=true ↔ c.Wins i.val) :
    {k : Nat // a<k ∧ k≤b ∧ c.First k} :=
  r.find (padded a b t) (r.padded_sound t s)

#print axioms padded_sound
#print axioms findLocal
end IntervalReceipt
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
