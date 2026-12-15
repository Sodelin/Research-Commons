import SpikeShellNormSum
import SpikePartUniqueness
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open SignedOrderCore PairArithmetic

theorem scale_adjacent_strict (i : Nat) : scale4 i < scale4 (i+1) := by
  change scale4 i < 4*scale4 i
  have u := ltScale (positiveScale4 i) (show (1:Int)<4 by decide)
  rw [timesComm (scale4 i) 1,Int.one_mul,timesComm (scale4 i) 4] at u
  exact u

theorem scale_strict {i j : Nat} (h : i<j) : scale4 i < scale4 j :=
  tri (scale_adjacent_strict i) (scale_monotone h)

theorem seam_norm_strict {i j : Nat} (h : i<j) :
    less (rat (geometricNorm j)) (rat (geometricNorm i)) := by
  apply CutHost.embed.mpr
  change 1*(5*scale4 i) < 1*(5*scale4 j)
  rw [Int.one_mul,Int.one_mul]
  exact ltScale (positive 4) (scale_strict h)

/-- Strict improvement in either component persists when the other
component weakly improves. -/
theorem strict_pair_right {A B C D : Point} (h : ¬less C A) (g : less B D) :
    less (plusPoint A B) (plusPoint C D) :=
  (replace_order (commute _ _) (commute _ _)).mpr (raise_left g h)

#print axioms scale_adjacent_strict
#print axioms scale_strict
#print axioms seam_norm_strict
#print axioms strict_pair_right
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
