import SpikeAlignedShells
import SpikeRemainderNorm
import SpikeCoarseVariation
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (rat)
open ModulusZone (Value)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic

def alignedDeficit (n : Nat) : Value :=
  ⟨2,15*scale4 n,mulPos (positive 14) (positiveScale4 n)⟩

def geometricNorm (n : Nat) : Value :=
  ⟨1,5*scale4 n,mulPos (positive 4) (positiveScale4 n)⟩

private theorem product_grid (a b d : Int) : (a*d)*(b*d) = (a*b)*(d*d) := by
  rw [slide, SignedOrderCore.switch d b d, ←slide]

theorem tail_deficit_bill (n : Nat) :
    CutHost.Same
      (plusPoint (rat (geometricNorm n)) (rat (alignedDeficit n))) (rat (thirdTail n)) := by
  refine via (ratPlus _ _) (stock_rat ?_)
  let d := scale4 n
  change (1*(15*d) + 2*(5*d))*(3*d) = 1*((5*d)*(15*d))
  rw [Int.one_mul,Int.one_mul,←slide 2 5 d,←distributeLeft]
  change (25*d)*(3*d)=(5*d)*(15*d)
  rw [product_grid,product_grid]
  rfl

theorem remainder_deficit (n : Nat) :
    CutHost.Same (integral (abs_ready (prefixReady n)))
      (plusPoint (absolute (integral (prefixReady n))) (rat (alignedDeficit n))) := by
  cases n with
  | zero => exact coarse_deficit_exact
  | succ n =>
    exact via (abs_remainder n)
      (back (via (plus_congr (norm_remainder n) (identity _)) (tail_deficit_bill (n+1))))

theorem aligned_exact_deficit (n : Nat) :
    CutHost.Same (integral (abs_ready whole))
      (plusPoint (variation (alignedFrom 0 n) whole) (rat (alignedDeficit n))) := by
  exact aligned_reduces 0 n _ (by simpa only [Nat.zero_add] using remainder_deficit n)

#print axioms tail_deficit_bill
#print axioms remainder_deficit
#print axioms aligned_exact_deficit
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
