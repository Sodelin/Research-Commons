import SpikeLadderTranscriptExact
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

















theorem probe_nodup (flag : Nat → Bool) (f a d : Nat) :
    (logged flag f a d).2.Nodup := by
  induction f generalizing a d with
  | zero => exact .nil
  | succ f ih =>
    cases d with
    | zero => exact .nil
    | succ d =>
      let H := splitHalf d
      let p := a+H.1
      change List.Nodup (p::(if flag p=true then logged flag f a H.1 else logged flag f (p+1) H.2).2)
      by_cases h : flag p=true
      · rw [if_pos h]
        exact .cons (fun k m e=>Nat.not_lt_of_ge (Nat.le_of_eq e) (probe_range _ _ _ _ m).2) (ih _ _)
      rw [if_neg h]
      exact .cons (fun k m e=>Nat.not_lt_of_ge (e.symm ▸ Nat.le_refl p) (probe_range _ _ _ _ m).1) (ih _ _)

#print axioms probe_nodup
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
