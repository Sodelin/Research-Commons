import SpikeCutoffLiveTree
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

























namespace CutoffInformation














namespace QueryLower

private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

theorem optimal_live (xs : List Entry) (hi k : Nat) (u : Upper xs=some hi)
    (a : Lower xs≤hi) (fit : Fits k xs) :
    Live k xs ((optimalPlan xs hi u a).tree.record k xs) := by
  let d := hi-Lower xs
  exact synth_live (leastHeight d) (Lower xs) d k xs rfl
    (u.trans (congrArg some (width_exact a).symm)) (enough d) fit

theorem optimal_identifies (xs : List Entry) (hi k : Nat) (u : Upper xs=some hi)
    (a : Lower xs≤hi) (fit : Fits k xs) :
    Identifies k ((optimalPlan xs hi u a).tree.record k xs) :=
  finished (optimal_live xs hi k u a fit)

#print axioms optimal_live
#print axioms optimal_identifies
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
