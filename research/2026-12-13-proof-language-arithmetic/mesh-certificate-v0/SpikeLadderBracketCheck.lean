import SpikeLadderExponential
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










theorem checkBracket (j : Nat) (up : Flag c (capacity (j+1))) (down : Flag c (capacity j))
    (u : up.bit=true) (d : down.bit=false) :
    c.Wins (capacity (j+1)) ∧
      (∀ k, k≤capacity j → ¬c.Wins k) ∧
      (∀ k, capacity (j+1)≤k → c.Wins k) := by
  have w := up.sound.mp u
  exact ⟨w,fun k h e=>Bool.noConfusion (d.symm.trans
    (down.sound.mpr (c.strict_persists h e))),fun k h=>c.strict_persists h w⟩

def finishBracket (f : Nat → Bool) (test : c.Check f) (j : Nat)
    (up : Flag c (capacity (j+1))) (down : Flag c (capacity j))
    (u : up.bit=true) (d : down.bit=false) :
    {k : Nat // capacity j < k ∧ k ≤ capacity (j+1) ∧ c.First k} := by
  let p := capacity j
  have eq : p+1+p=capacity (j+1) := Nat.add_right_comm _ _ _
  have h := c.checkBracket j up down u d
  have z := c.finish f test (p+1) p (eq.symm ▸ h.1)
    (fun k a=>h.2.1 k (Nat.le_of_lt_succ a))
  exact ⟨z.val,z.property.1,eq ▸ z.property.2.1,z.property.2.2⟩

#print axioms checkBracket
#print axioms finishBracket
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
