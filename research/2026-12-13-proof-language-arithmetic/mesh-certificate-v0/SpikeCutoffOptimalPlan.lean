import SpikeCutoffSynthesis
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
open Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

def fitsHeight (d H : Nat) : Bool := decide (d≤capacity H)

theorem cofinal (d : Nat) : CofinalColor (fitsHeight d) true := by
  intro n
  exact ⟨n+d,Nat.le_add_right _ _,decide_eq_true
    (Nat.le_trans (Nat.le_add_left d n) (capacity_index _))⟩

def leastHeight (d : Nat) : Nat := (nextHit (fitsHeight d) true 0 (cofinal d)).val

theorem enough (d : Nat) : d≤capacity (leastHeight d) :=
  of_decide_eq_true (nextHit (fitsHeight d) true 0 (cofinal d)).property.2.1

theorem minimalHeight (d H : Nat) (h : d≤capacity H) : leastHeight d≤H :=
  (nextHit (fitsHeight d) true 0 (cofinal d)).property.2.2 H (Nat.zero_le _) (decide_eq_true h)

structure Plan (xs : List Entry) (hi : Nat) where
  height : Nat
  tree : Tree height
  sound : ∀ k,Fits k xs → tree.out k=k
  shortest : ∀ {H : Nat} (t : Tree H), (∀ k,Fits k xs → t.out k=k) → height≤H

def optimalPlan (xs : List Entry) (hi : Nat) (u : Upper xs=some hi) (a : Lower xs≤hi) :
    Plan xs hi :=
  let d := hi-Lower xs
  let H := leastHeight d
  ⟨H,fromReceipts H xs hi,reconstruct H xs hi u a (enough d),
    fun t h=>minimalHeight d _ (receipt_lower t xs hi u a h)⟩

#print axioms enough
#print axioms minimalHeight
#print axioms optimalPlan
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
