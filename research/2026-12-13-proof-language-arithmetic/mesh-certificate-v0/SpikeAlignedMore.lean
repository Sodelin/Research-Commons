import SpikeAllDivisionOptimum
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open CircleCover (reflect)
open SignedOrderCore PairArithmetic

theorem deficit_decreases (n : Nat) :
    less (rat (alignedDeficit (n+1))) (rat (alignedDeficit n)) := by
  apply CutHost.embed.mpr
  change 2*(15*scale4 n) < 2*(15*scale4 (n+1))
  exact ltScale (positive 1) (ltScale (positive 14) (scale_adjacent_strict n))

theorem cancel_strict_right {X Y C : Point}
    (h : less (plusPoint X C) (plusPoint Y C)) : less X Y := by
  exact (replace_order (rev_add (commute X C)) (rev_add (commute Y C))).mp
    (strict_right (reflect C) h)

theorem aligned_more (n k : Nat) :
    less (variation (alignedFrom n k) (prefixReady n))
      (variation (alignedFrom n (k+1)) (prefixReady n)) := by
  let V := variation (alignedFrom n k) (prefixReady n)
  let W := variation (alignedFrom n (k+1)) (prefixReady n)
  let c := rat (alignedDeficit (n+k))
  let d := rat (alignedDeficit (n+(k+1)))
  have a := aligned_reduces n k _ (remainder_deficit (n+k))
  have b := aligned_reduces n (k+1) _ (remainder_deficit (n+(k+1)))
  have r : less d c := by
    dsimp [c,d]
    rw [Nat.add_succ]
    exact deficit_decreases _
  have s : CutHost.Same (plusPoint V c) (plusPoint W d) := via (back a) b
  exact cancel_strict_right ((replace_order (identity (plusPoint V d)) s).mp (strict_right V r))

#print axioms deficit_decreases
#print axioms cancel_strict_right
#print axioms aligned_more
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
