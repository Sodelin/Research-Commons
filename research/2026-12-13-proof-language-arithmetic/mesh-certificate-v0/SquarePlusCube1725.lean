import PolynomialChartSubstitution1725
set_option autoImplicit false
namespace SquarePlusCube
open ModulusZone (Value)
open MovingWindow (atom Near)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic
open Spike.Stack (symV transV both)
open UnitPowerModulus (power)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open RationalDensity (Graph)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open CofinalChart (Chart inverse_inside)

def f (x : Value) := add (power 2 x) (power 3 x)
def D (x : Value) := add (FinitePowerSecant.derivative 1 x) (FinitePowerSecant.derivative 2 x)
def S (x y : Value) := add (FinitePowerSecant.secant 1 x y) (FinitePowerSecant.secant 2 x y)

theorem tilt : PolynomialWidth.Tilt f S D 8 :=
  PolynomialWidth.combine (PolynomialWidth.power_tilt 0) (PolynomialWidth.power_tilt 1)

private theorem push {j : Int} (hj : 0<j) {x y : Value} (hx : le (atom 0) x)
    (p : lt x y) (e : Sep j (power 2 x) (power 2 y)) : Sep j (f x) (f y) := by
  have w := UnitPowerModulus.weakly 2 hx (weak p)
  have E : Sep j (add (power 2 x) (power 3 x)) (add (power 2 y) (power 3 x)) := by
    exact (FamilyFTC.shiftSep (power 2 x) (power 2 y) (power 3 x) j).mpr e
  exact CutMesh.right hj (Spike.Stack.monotone _ w) E

theorem chart : Chart f (atom 0) (atom 1) := by
  refine ⟨weak (show (0:Int)<1 from positive 0),?_,?_,?_,?_⟩
  · intro x y hx xy _
    exact both (UnitPowerModulus.weakly 1 hx xy) (UnitPowerModulus.weakly 2 hx xy)
  · intro x y hx xy _
    have j := mulPos x.pos y.pos
    have g := AffineTiltFTC.strict_sep xy
    have s := UnitPowerModulus.inverse_rank 1 j hx g
    have h := UnitPowerModulus.ipow_pos j 2
    exact RelationalTail.pos h (push h hx xy s)
  · intro j hj
    have h2 := mulPos (positive 1) hj
    obtain ⟨k,hk, K⟩ := CofinalChart.upper (UnitPowerModulus.chart 1) h2
    obtain ⟨i,hi, I⟩ := CofinalChart.upper (UnitPowerModulus.chart 2) h2
    have pos := tri hk (FiniteModulusSum.int_sum _ _ hk hi).1
    refine ⟨k+i,pos,?_⟩
    intro x y hx xy yb h
    apply order
    intro bad
    have n : Near (k+i) x y := ⟨fun p=>noLt p bad,fun s=>noLt (weak xy) (RelationalTail.pos pos s)⟩
    exact (FiniteModulusSum.sum _ _ _ hk hi K I ⟨hx,transV (weak xy) yb⟩
      ⟨transV hx (weak xy),yb⟩ n).1 h
  · intro j hj
    have h := UnitPowerModulus.ipow_pos hj 2
    exact ⟨j^2,h,fun x y hx _ e=>push h hx (RelationalTail.pos hj e) (UnitPowerModulus.inverse_rank 1 hj hx e)⟩

theorem rooted {G : Graph} (g : Integrates G (f (atom 0)) (f (atom 1)))
    (d : PolynomialChartSubstitution.PreimageDense f G (atom 0) (atom 1)) {U V : Point}
    (h : Inside (f (atom 0)) (f (atom 1)) U) (w : Inside (f (atom 0)) (f (atom 1)) V) :
    Agree (intrinsic (PolynomialWidth.Pull f D G) (inverse_inside chart h) (inverse_inside chart w))
      (intrinsic G h w) := by
  have p : PowerIntegral.Enclosed (atom 0) (atom 1) := ⟨refl _,show (0:Int)<1 from positive 0,refl _⟩
  exact CofinalChartIntegral.rooted_order_free chart p.2.1
    (PolynomialWidth.automatic_budget tilt p (CofinalChartIntegral.geometry chart) g)
    (OrdinaryTag.supply.mpr ⟨p.2.1,PolynomialChartSubstitution.density.mpr d⟩) g h w

#print axioms tilt
#print axioms chart
#print axioms rooted
end SquarePlusCube

