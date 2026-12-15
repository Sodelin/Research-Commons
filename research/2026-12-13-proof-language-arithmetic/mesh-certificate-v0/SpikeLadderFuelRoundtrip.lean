import SpikeLadderUnorderedFuel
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























theorem fuel_free_honest_ordered (flag : Nat → Bool) (f a d : Nat) (h : d≤f) :
    Fuel.interpretExact a d (raw flag f a d)=some (logged flag f a d).1 :=
  (Fuel.exists_fuel a d _ _).mpr ⟨f,honest_gen flag f a d h⟩

theorem fuel_free_permutation (flag : Nat → Bool) (f a d : Nat) (xs : List Entry)
    (h : d≤f) (p : xs.Perm (raw flag f a d)) :
    UnorderedFuel.reorderExact a d xs=some (raw flag f a d) :=
  (UnorderedFuel.independent a d _ _).mpr ⟨f,honest_permutations flag f a d xs h p⟩

#print axioms fuel_free_honest_ordered
#print axioms fuel_free_permutation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
