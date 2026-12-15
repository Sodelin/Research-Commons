import SpikeSignedTotal
import SpikePartUniqueness
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open ModulusZone (Value)
open CutHost (rat)
open SignedOrderCore (positive)

def fifteenth : Value := ⟨1,15,positive 14⟩
def fourFifteenths : Value := ⟨4,15,positive 14⟩

theorem wave_exact_parts :
    CutHost.Same (integral (pos_ready whole)) (rat fourFifteenths) ∧
    CutHost.Same (integral (neg_ready whole)) (rat fifteenth) := by
  have ns : CutHost.Same (plusPoint (rat fifth) (rat fifteenth)) (rat fourFifteenths) :=
    via (ratPlus _ _) (stock_rat (by rfl))
  have ts : CutHost.Same (plusPoint (rat fourFifteenths) (rat fifteenth)) (rat third) :=
    via (ratPlus _ _) (stock_rat (by rfl))
  exact integral_parts_unique whole
    (back (via (plus_congr exact_signed_total (identity _)) ns))
    (via exact_absolute_total (back ts))

#print axioms wave_exact_parts
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
