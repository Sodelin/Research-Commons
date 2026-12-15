import SignedHeightCriterion
import PrimitiveIncrement
set_option autoImplicit false
namespace SignedBaselineLift
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Late Family Cauchy)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic

/-- Every late defect reading can be realized as the difference of a
    changed reading and a reference reading at the same refinement. -/
def Realizes (D G H : Family) := ∀ n d, Late D n d →
  ∃ g h, Late G n g ∧ Late H n h ∧ Same d (add h (neg g))

theorem cauchy {D G H : Family} (lift : Realizes D G H)
    (g : Cauchy G) (h : Cauchy H) : Cauchy D := by
  intro k hk
  obtain ⟨n, close⟩ := PrimitiveIncrement.below h g k hk
  refine ⟨n, ?_⟩
  intro p q hp hq bad
  obtain ⟨gp, wp, agp, awp, ep⟩ := lift n p hp
  obtain ⟨gq, wq, agq, awq, eq⟩ := lift n q hq
  exact close _ _ (PrimitiveIncrement.late.mpr ⟨wp, gp, awp, agp, rfl⟩)
    (PrimitiveIncrement.late.mpr ⟨wq, gq, awq, agq, rfl⟩)
    (GaugeReplay.carrySep eq ep bad)

theorem necessary {a b : Value} {D G H : Graph} (ab : CutAudit.lt a b)
    (zero : ∀ t, D t (MovingWindow.atom 0))
    (lift : Realizes (ordinary D a b) (ordinary G a b) (ordinary H a b))
    (g : Integrates G a b) (h : Integrates H a b) : Integrates D a b := by
  have supplied := OptionalReadout.anchor_supplies (OptionalReadout.ordinary_anchor ab zero)
  exact ⟨supplied, CleanCut.cut supplied
    (cauchy lift (MixedCriterion.law g.2) (MixedCriterion.law h.2))⟩

#print axioms cauchy
#print axioms necessary
end SignedBaselineLift
