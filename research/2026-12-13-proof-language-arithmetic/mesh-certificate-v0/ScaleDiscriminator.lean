import Polygon
set_option autoImplicit false
namespace ScaleDiscriminator
open GaussianCleared TriangleResidual Polygon Slit

-- First positive resolution: valid exact receipt at scale 1 and scale 5
-- on one stock, even though the unreduced integer evaluator drops it.
theorem one_stock_two_scales :
    pay 2 (z 1 0 (sc 1 E) (sc 1 N)) (twice (sub (sc 1 N) (sc 1 E))) (0,4) ∧
    pay 2 (z 1 0 (sc 5 E) (sc 5 N)) (twice (sub (sc 5 N) (sc 5 E))) (0,4) ∧
    cell 2 1 0 (sc 1 E) (sc 1 N) = (0,4) ∧
    cell 2 1 0 (sc 5 E) (sc 5 N) = (0,0) := by
  unfold TriangleResidual.pay
  decide

theorem raw_readout_depends_on_scale_at_fixed_stock :
    q 1 2 1 true E N ≠ q 5 2 1 true E N := by decide

theorem replenished_raw_readout_keeps_normalized_value :
    50*q 1 2 1 true E N = 2*q 5 50 1 true E N := by decide

theorem unit_stock_suffices_for_scaled_example :
    TriangleResidual.pay 1 (z 1 0 (sc 5 E) (sc 5 N))
      (twice (sub (sc 5 N) (sc 5 E))) (0,2) := by
  unfold TriangleResidual.pay
  decide
#print axioms unit_stock_suffices_for_scaled_example
#print axioms one_stock_two_scales
#print axioms raw_readout_depends_on_scale_at_fixed_stock
#print axioms replenished_raw_readout_keeps_normalized_value
end ScaleDiscriminator
