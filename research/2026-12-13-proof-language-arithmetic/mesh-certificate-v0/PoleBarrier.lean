import PoleIntegral
set_option autoImplicit false
namespace SimplePole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PrimitiveChord (Receipt gapV)
open AdjacentSplice (Same)
open MovingWindow (atom)
open SegmentFTC (along)
open PlaneTaylor (pt)
open EndpointMotion (add)
open OrientedCut (neg)
open PolygonMesh (Path)

def first := along (offset 0 1 0) (pt 1 0) (lo 0)
def last := along (offset 6 0 (-1)) (pt 0 (-1)) (hi 6)
theorem exact_return : first = last := by
  have e : first=(atom 0,atom (-1)) := by rfl
  have f : last=(atom 0,atom (-1)) := by rfl
  exact e.trans f.symm

-- There cannot be even a single admissible-tag local primitive receipt
-- for the imaginary part of this actual rational square.
theorem no_receipt (H : Vector → Value) : ¬ Receipt (-1) false H square := by
  intro h
  have d := PrimitiveChord.smooth h ready
  have p := (d (atom 3)).1.mp positive_imag
  change CutAudit.lt (atom 3) (gapV H first last) at p
  rw [exact_return] at p
  have z (x : Value) : Same (add x (neg x)) (atom 0) := by
    dsimp only [Same,atom,add,AdjacentSplice.plus,OrientedCut.neg]
    rw [timesComm (-x.v),timesNeg,timesComm x.d x.v,inverse,zeroTimes,zeroTimes]
  have q := GaugeReplay.carryLt (show Same (atom 3) (atom 3) from rfl) (z (H last)) p
  exact (show ¬CutAudit.lt (atom 3) (atom 0) by unfold CutAudit.lt;decide) q

#print axioms exact_return
#print axioms no_receipt
end SimplePole
