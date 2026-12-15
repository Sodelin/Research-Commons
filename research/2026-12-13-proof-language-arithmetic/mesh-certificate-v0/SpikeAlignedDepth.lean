import SpikeAlignedDeficit
import SpikeGreedyHit
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open CutHost (rat less)
open SignedOrderCore PairArithmetic
open Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

def DepthWithin (p : Value) (n : Nat) :=
  ¬less (rat p) (rat (alignedDeficit n))

def depthTest (p : Value) (n : Nat) : Bool :=
  decide (2*p.d ≤ p.v*(15*scale4 n))

theorem depth_test (p : Value) (n : Nat) :
    depthTest p n = true ↔ DepthWithin p n := by
  unfold depthTest DepthWithin
  constructor
  · intro e h
    exact noLt (of_decide_eq_true e) (CutHost.embed.mp h)
  · intro e
    exact decide_eq_true (order (fun h => e (CutHost.embed.mpr h)))

theorem scale_monotone {n m : Nat} (h : n≤m) : scale4 n ≤ scale4 m := by
  induction h with
  | refl => exact refl _
  | @step m _ ih =>
    apply tri ih
    change scale4 m ≤ 4*scale4 m
    have e := rightScale (positiveScale4 m) (show (1:Int)≤4 by decide)
    rw [Int.one_mul] at e
    exact e

theorem depth_monotone {p : Value} (hp : 0<p.v) {n m : Nat} (h : n≤m) :
    DepthWithin p n → DepthWithin p m := by
  intro d
  apply (depth_test _ _).mp
  apply decide_eq_true
  have f : 2*p.d ≤ p.v*(15*scale4 n) := of_decide_eq_true ((depth_test _ _).mpr d)
  exact tri f (scale hp (scale (positive 14) (scale_monotone h)))

theorem depth_cofinal (p : Value) (hp : 0<p.v) : CofinalColor (depthTest p) true := by
  obtain ⟨i,room⟩ := denominator_room p
  intro n
  let m := n+(i+1)
  have q : i+1 ≤ m := Nat.le_add_left _ _
  have h : n ≤ m := Nat.le_add_right _ _
  have e := rightScale (positiveScale4 m) (show (1:Int)≤15 by decide)
  rw [Int.one_mul] at e
  have f := rightScale (mulPos (positive 14) (positiveScale4 m)) (show (1:Int)≤p.v from hp)
  rw [Int.one_mul] at f
  exact ⟨m,h,decide_eq_true (tri (weak room) (tri (scale_monotone q) (tri e f)))⟩

/-- Computes the smallest sufficient aligned depth, without a supplied
search bound or a chosen witness; not a minimum over arbitrary partitions. -/
def earliestDepth (p : Value) (hp : 0<p.v) : Nat :=
  (nextHit (depthTest p) true 0 (depth_cofinal p hp)).val

theorem depth_exact_price (p : Value) (hp : 0<p.v) (n : Nat) :
    DepthWithin p n ↔ earliestDepth p hp ≤ n := by
  have e := (nextHit (depthTest p) true 0 (depth_cofinal p hp)).property
  exact ⟨fun h => e.2.2 n (Nat.zero_le _) ((depth_test _ _).mpr h),
    fun h => depth_monotone hp h ((depth_test _ _).mp e.2.1)⟩

def hundredth : Value := ⟨1,100,positive 99⟩
#eval earliestDepth hundredth (positive 0)
#print axioms depth_test
#print axioms scale_monotone
#print axioms depth_monotone
#print axioms depth_cofinal
#print axioms depth_exact_price
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
