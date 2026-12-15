import PolynomialAffineDiagonal
import DirectedPolynomialLinearity
set_option autoImplicit false

namespace PolynomialAffineCollapse
open ModulusZone (Value)
open CutHost (Point)
open CutAudit (lt)
open ClosureTag (Inside)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open RelationalTail (Family Late)
open CalibrationCharacterization (Ready)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open PolynomialIntegralScalar (mapped map_late map_ready)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open PolynomialPrimitiveBuilder (graph)

private theorem mul_zero (x : Value) : Same (RealLinear.mul x (atom 0)) (atom 0) := by
  dsimp only [Same, RealLinear.mul, atom]
  rw [timesComm x.v 0, zeroTimes, zeroTimes, zeroTimes]

/-- Even wildly non-Cauchy observations yield a constant readout under
    multiplication by zero. There is no source regularity hypothesis. -/
theorem zero_readout (F : Family) :
    Agree (mapped (atom 0) F) (constant (atom 0)) := by
  have badSelf {k : Int} (hk : 0<k) (h : RelationalTail.Sep k (atom 0) (atom 0)) :
      False := noLt (refl _) (RelationalTail.pos hk h)
  constructor
  · intro k hk
    refine ⟨0,?_⟩
    rintro x _ hx ⟨_,_,rfl⟩ b
    obtain ⟨u,_,rfl⟩ := map_late.mp hx
    exact badSelf hk (GaugeReplay.carrySep rfl (mul_zero u) b)
  · intro k hk
    refine ⟨0,?_⟩
    rintro _ y ⟨_,_,rfl⟩ hy b
    obtain ⟨u,_,rfl⟩ := map_late.mp hy
    exact badSelf hk (GaugeReplay.carrySep (mul_zero u) rfl b)

/-- Observations at every precision are necessary only to make the
    degenerate readout inhabited at every precision. -/
theorem zero_supply {F : Family} :
    RelationalTail.Supply (mapped (atom 0) F) ↔ RelationalTail.Supply F := by
  constructor
  · intro f n
    obtain ⟨_, h⟩ := f n
    obtain ⟨x, hx, _⟩ := map_late.mp h
    exact ⟨x,hx⟩
  · intro f n
    obtain ⟨x,hx⟩ := f n
    exact ⟨_,map_late.mpr ⟨x,hx,rfl⟩⟩

/-- Constant affine substitutions give the zero integral on all
    represented endpoint pairs, with no endpoint comparison. -/
theorem collapsed {a b : Value} (r C : Value) (cs : List Value) (ab : lt a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic (graph (PolynomialAffineDiagonal.integrand r (atom 0) cs)) x y)
      (constant (atom 0)) := by
  let ds := PolynomialAffineCompiler.compile r (atom 0) cs
  have k : Ready (intrinsic (graph ds) x y) := IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _)
    (PolynomialPrimitiveBuilder.integrable C ds ab) x y
  exact NamedGraph.trans (map_ready (atom 0) k).1
    (DirectedPolynomialLinearity.scale_all (atom 0) C ds ab x y) (zero_readout _)

#print axioms zero_readout
#print axioms zero_supply
#print axioms collapsed
end PolynomialAffineCollapse
