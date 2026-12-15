import SpikeWaveParts
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open CutHost (rat)
open MovingWindow (atom)
open SignedOrderCore (positive)

def coarse : Division origin (site 0) := .leaf (dyadic_positive 0)
def coarseDeficit : Value := ⟨2,15,positive 14⟩

theorem variation_coarse : CutHost.Same (variation coarse whole) (rat fifth) := by
  have t : (integral whole).L (atom 0) :=
    (exact_signed_total (atom 0)).1.mpr (by change (0:Int)<1; exact positive 0)
  exact via (positive_side (fun u => (integral whole).core.apart _ t u)) exact_signed_total

theorem coarse_deficit_exact :
    CutHost.Same (integral (abs_ready whole))
      (plusPoint (variation coarse whole) (rat coarseDeficit)) := by
  have t : CutHost.Same (plusPoint (rat fifth) (rat coarseDeficit)) (rat third) :=
    via (ratPlus _ _) (stock_rat (by rfl))
  exact via exact_absolute_total (back (via (plus_congr variation_coarse (identity _)) t))

#print axioms variation_coarse
#print axioms coarse_deficit_exact
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
