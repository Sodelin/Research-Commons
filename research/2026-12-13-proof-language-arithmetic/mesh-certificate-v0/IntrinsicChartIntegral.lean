import ExpandingChartIntegral1650
set_option autoImplicit false
namespace IntrinsicChartIntegral
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point less)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RealWindow (readings)
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open DirectedWindowCalculus (Orientation directed)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ExpandingChart (Chart forward inverse forward_inside inverse_inside)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
variable {G H : Graph} {a b d e : Value} {f : Value→Value} {X Y U V : Point}

private theorem ready {G : Graph} {a b : Value} {X Y : Point}
    (g : Integrates G a b) (x : Inside a b X) (y : Inside a b Y) :
    CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

private theorem no_order {P Q : Point} (s : CutHost.Same P Q) : ¬less P Q := by
  rintro ⟨z,u,l⟩
  exact P.core.apart z ((s z).1.mpr l) u

private theorem mirror {F H : RelationalTail.Family} (r : Agree F H) :
    Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : RelationalTail.Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

def orientation (u : Inside d e U) (v : Inside d e V)
    (F : less X Y ↔ less U V) (R : less Y X ↔ less V U) (o : Orientation a b X Y) :
    Orientation d e U V :=
  match o with
  | .forward s => .forward ⟨u.1,F.mp s.2.1,v.2⟩
  | .backward s => .backward ⟨v.1,R.mp s.2.1,u.2⟩
  | .equal s => .equal (CutHost.tight (fun z=>no_order s (F.mpr z))
      (fun z=>no_order (fun q=>⟨(s q).1.symm,(s q).2.symm⟩) (R.mpr z)))

/-- Strict agreement in both orders promotes to intrinsic agreement for any
    closed represented pair, without selecting a comparison branch. -/
theorem from_strict (h : Integrates H a b) (g : Integrates G d e)
    (x : Inside a b X) (y : Inside a b Y) (u : Inside d e U) (v : Inside d e V)
    (F : less X Y ↔ less U V) (R : less Y X ↔ less V U)
    (go : less X Y → Agree (readings H a b X Y) (readings G d e U V))
    (back : less Y X → Agree (readings H a b Y X) (readings G d e V U)) :
    Agree (intrinsic H x y) (intrinsic G u v) := by
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready h x y) (ready g u v) x y
  intro o
  let q := orientation u v F R o
  have A := PaddedAnchorChart.directed_read (anchor_left a) h x y o
  have B := PaddedAnchorChart.directed_read (anchor_left d) g u v q
  have p : Agree (directed H o) (directed G q) := by
    cases o with
    | forward s => exact go s.2.1
    | backward s => exact mirror (back s.2.1)
    | equal s =>
      have c := (DirectedWindowCalculus.directed_ready h (Orientation.equal s)).2
      exact ⟨c,c⟩
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g q).1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready h o).1 A p) ⟨B.2,B.1⟩

theorem forward_order_free (c : Chart f a b) (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic H x y) (intrinsic G (forward_inside c x) (forward_inside c y)) := by
  have h := (MonotoneMeshBudget.recover c.geometry J ab s g).1
  exact from_strict h g x y (forward_inside c x) (forward_inside c y)
    (ExpandingChartOrder.exact c x y).symm (ExpandingChartOrder.exact c y x).symm
    (ExpandingChartIntegral.strict c ab J s g x y)
    (ExpandingChartIntegral.strict c ab J s g y x)

theorem rooted_order_free (c : Chart f a b) (ab : lt a b) (J : MonotoneMeshBudget.Cofinal f H G a b)
    (s : Supply (ordinary H a b)) (g : Integrates G (f a) (f b))
    (u : Inside (f a) (f b) U) (v : Inside (f a) (f b) V) :
    Agree (intrinsic H (inverse_inside c u) (inverse_inside c v)) (intrinsic G u v) := by
  have h := (MonotoneMeshBudget.recover c.geometry J ab s g).1
  exact from_strict h g (inverse_inside c u) (inverse_inside c v) u v
    (ExpandingChartOrder.inverse_order c u v) (ExpandingChartOrder.inverse_order c v u)
    (fun q=>ExpandingChartIntegral.rooted_strict c ab J s g u v ((ExpandingChartOrder.inverse_order c u v).mp q))
    (fun q=>ExpandingChartIntegral.rooted_strict c ab J s g v u ((ExpandingChartOrder.inverse_order c v u).mp q))

#print axioms orientation
#print axioms from_strict
#print axioms forward_order_free
#print axioms rooted_order_free
end IntrinsicChartIntegral
