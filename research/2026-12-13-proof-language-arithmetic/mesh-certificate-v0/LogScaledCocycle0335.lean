import IntegralCocycleLog0335
import ReciprocalScale0335
set_option autoImplicit false
namespace CoefficientPole.LogScaledCocycle0335
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open CutHost (Point)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (point)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open IntrinsicWindowTransport (inside_grow)
open ReciprocalIntegrable0335 (graph)

/-- Additivity for the actual reciprocal integral in a common positive
    ambient chart. Scaling can carry either endpoint in either direction;
    the only geometry supplied is enclosure of the two charts. -/
theorem scaled (c : Value) (C : 0<c.v) {a b l u : Value}
    (A : 0<a.v) (AB : lt a b) (L : 0<l.v) (LU : lt l u)
    (LA : le l a) (BU : le b u)
    (LCA : le l (affine (atom 0) c a)) (CBU : le (affine (atom 0) c b) u)
    {O Y : Point} (HO : Inside a b O) (HY : Inside a b Y) :
    let h0 := inside_grow LA BU HO
    let hy := inside_grow LA BU HY
    let hc := inside_grow LCA CBU ((AffineOrderIsomorphism.inside_pos (r:=atom 0) a b O C).mpr HO)
    let hcy := inside_grow LCA CBU ((AffineOrderIsomorphism.inside_pos (r:=atom 0) a b Y C).mpr HY)
    Agree (pair (intrinsic graph h0 hc) (intrinsic graph h0 hy)) (intrinsic graph h0 hcy) := by
  dsimp only
  have AS : 0<(affine (atom 0) c a).v := by
    rw [affine,Spike.Stack.ze]
    exact Int.mul_pos A C
  have H := ReciprocalIntegrable0335.integrable L LU
  have S := ReciprocalIntegrable0335.integrable A AB
  have T := ReciprocalIntegrable0335.integrable AS (PolynomialPointSubstitution.rational_pos (r:=atom 0) AB C)
  let o' := (AffineOrderIsomorphism.inside_pos (r:=atom 0) a b O C).mpr HO
  let y' := (AffineOrderIsomorphism.inside_pos (r:=atom 0) a b Y C).mpr HY
  have E := IntrinsicWindowTransport.grow LA BU (fun _ _ _ _ z => z) S H HO HY
  have F := IntrinsicWindowTransport.grow LCA CBU (fun _ _ _ _ z => z) T H o' y'
  have P := ReciprocalScale0335.intrinsic c C A AB HO HY
  have ready {p q : Value} {U V : Point} (G : OrdinaryFreeSeam.Integrates graph p q)
      (x : Inside p q U) (y : Inside p q V) :
      RelationalTail.Supply (intrinsic graph x y) :=
    (IntrinsicDirectedAnchor.ready (anchor_left p)
      (OneSidedTagObstruction.flat_integrates (anchor_left p) _) G x y).1
  apply IntegralCocycleLog0335.anchorMultiply H
  exact NamedGraph.trans (ready T o' y')
    (NamedGraph.trans (ready S HO HY) ⟨E.2,E.1⟩ P) F

#print axioms scaled
end CoefficientPole.LogScaledCocycle0335
