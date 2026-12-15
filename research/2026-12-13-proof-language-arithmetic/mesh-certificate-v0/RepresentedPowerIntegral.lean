import NestedCofinalChartIntegral
import PowerIntegral
set_option autoImplicit false
namespace RepresentedPowerIntegral
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point less)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open RelationalTail (Supply)
open OrdinaryTag (ordinary)
open RealWindow (Span readings)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open MovingWindow (atom)
open UnitPowerModulus (power chart)
open RepresentedUnitPower (InUnit declared_range)
open PowerIntegral (pull PreimageDense Enclosed)
open SignedOrderCore
variable {G : Graph} {a b : Value} {U V : Point}

def root (n : Nat) (U : Point) (h : InUnit U) :=
  CofinalChart.inverse (chart (n+1)) U (declared_range (n+1) h)

theorem local_enclosure (n : Nat) (p : Enclosed a b) (u : InUnit U) :
    Inside a b (root n U u) ↔ Inside (power (n+2) a) (power (n+2) b) U :=
  NestedCofinalChartEndpoint.enclosure (chart (n+1)) p.1 (weak p.2.1) p.2.2 (declared_range (n+1) u)

private theorem ambient_eq {a b c d : ModulusZone.Value} (la : a=c) (rb : b=d)
    (x : Inside a b U) (y : Inside a b V) (u : Inside c d U) (v : Inside c d V) :
    intrinsic G x y = intrinsic G u v := by
  cases la
  cases rb
  rfl

theorem local_order_free (n : Nat) (p : Enclosed a b) (g : Integrates G (atom 0) (atom 1))
    (d : PreimageDense n G a b) (u : InUnit U) (v : InUnit V)
    (l : Inside (power (n+2) a) (power (n+2) b) U)
    (r : Inside (power (n+2) a) (power (n+2) b) V) :
    Agree (intrinsic (pull n G) ((local_enclosure n p u).mpr l) ((local_enclosure n p v).mpr r))
      (intrinsic G u v) := by
  obtain ⟨B,b,h⟩ := IntegralOrdinateBound.bounded g
  have t : Integrates G (power (n+2) (atom 0)) (power (n+2) (atom 1)) := by
    rw [RepresentedUnitPower.zero,RepresentedUnitPower.one]
    exact g
  have Q := NestedCofinalChartIntegral.rooted (chart (n+1)) p.1 p.2.1 p.2.2
    (PowerIntegral.cofinal n p b h) (OrdinaryTag.supply.mpr ⟨p.2.1,PowerIntegral.density.mpr d⟩)
    t (declared_range (n+1) u) (declared_range (n+1) v)
    ((local_enclosure n p u).mpr l) ((local_enclosure n p v).mpr r)
  rw [ambient_eq (RepresentedUnitPower.zero (n+1)) (RepresentedUnitPower.one (n+1))
    (declared_range (n+1) u) (declared_range (n+1) v) u v] at Q
  exact Q

theorem local_strict (n : Nat) (p : Enclosed a b) (g : Integrates G (atom 0) (atom 1))
    (d : PreimageDense n G a b) (u : InUnit U) (v : InUnit V)
    (l : Inside (power (n+2) a) (power (n+2) b) U)
    (r : Inside (power (n+2) a) (power (n+2) b) V) (s : less U V) :
    Agree (readings (pull n G) a b (root n U u) (root n V v))
      (readings G (atom 0) (atom 1) U V) := by
  let A := (local_enclosure n p u).mpr l
  let B := (local_enclosure n p v).mpr r
  have a' : Span a b (root n U u) (root n V v) :=
    ⟨A.1,(RepresentedUnitPower.inverse_order (n+1) u v).mpr s,B.2⟩
  have b' : Span (atom 0) (atom 1) U V := ⟨u.1,s,v.2⟩
  have D := local_order_free n p g d u v l r
  have H := (PowerIntegral.recover n p g d).1
  have C := PaddedAnchorChart.strict (anchor_left a) H A B a'
  have F := PaddedAnchorChart.strict (anchor_left (atom 0)) g u v b'
  have R := IntrinsicDirectedAnchor.ready (anchor_left (atom 0))
    (OneSidedTagObstruction.flat_integrates (anchor_left (atom 0)) (atom 0)) g u v
  exact NamedGraph.trans R.1 (NamedGraph.trans
    (IntrinsicDirectedAnchor.ready (anchor_left a)
      (OneSidedTagObstruction.flat_integrates (anchor_left a) (atom 0)) H A B).1
    ⟨C.2,C.1⟩ D) F

#print axioms local_enclosure
#print axioms local_order_free
#print axioms local_strict
end RepresentedPowerIntegral
