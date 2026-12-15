import SpikeAlignedDeficit
import SpikeAlignedDepth
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (rat)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic

private theorem factor_quad (a b d : Int) : (a*d)*(b*d) = (a*b)*(d*d) := by
  rw [slide, SignedOrderCore.switch d b d, ←slide]

theorem shell_norm_sum (i : Nat) :
    CutHost.Same (absolute (integral (one_shell i)))
      (plusPoint (rat (geometricNorm (i+1))) (rat (geometricNorm i))) := by
  refine via (shell_attains i) (via (normalized_abs_shell i) (back ?_))
  refine via (ratPlus _ _) (stock_rat ?_)
  let d := scale4 i
  change (1*(5*d)+1*(5*(4*d)))*(4*d) = 1*((5*(4*d))*(5*d))
  rw [Int.one_mul,Int.one_mul,Int.one_mul,←slide 5 4 d,←distributeLeft]
  change (25*d)*(4*d)=(20*d)*(5*d)
  rw [factor_quad,factor_quad]
  rfl

theorem seam_norm_antitone {m n : Nat} (h : n≤m) :
    ¬CutHost.less (rat (geometricNorm n)) (rat (geometricNorm m)) := by
  intro e
  have r := CutHost.embed.mp e
  change 1*(5*scale4 m) < 1*(5*scale4 n) at r
  rw [Int.one_mul,Int.one_mul] at r
  exact noLt (scale (positive 4) (scale_monotone h)) r

#print axioms shell_norm_sum
#print axioms seam_norm_antitone
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
