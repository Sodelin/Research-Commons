import CompletedLogProductTransfer0405
import ProductChart0405
import RationalLogProbe0405
set_option autoImplicit false
namespace CoefficientPole.CompletedLogProduct0405
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open MovingWindow (atom)
open MetricChart (Close)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open PiecewiseMesh (pair)
open RelationalTail (lower_cutoff)
open SignedOrderCore (weak)
open ProductChart0405 (insideFromCuts)

/-- The represented logarithm takes completed multiplication to addition.
    The rational witnesses for the two factors are independent; only
    their product is used for the third probe. -/
theorem onChart {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (A1 : le a (atom 1)) (B1 : le (atom 1) b)
    (XL : X.L a) (XU : X.U b) (YL : Y.L a) (YU : Y.U b)
    (ZL : (ProductPoint0405.point X Y).L a) (ZU : (ProductPoint0405.point X Y).U b) :
    let O := ChartFreeDirectedFTC.inside_rat A1 B1
    Agree (pair (intrinsic graph O (insideFromCuts XL XU))
      (intrinsic graph O (insideFromCuts YL YU))) (intrinsic graph O (insideFromCuts ZL ZU)) := by
  dsimp only
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HX := insideFromCuts XL XU
  let HY := insideFromCuts YL YU
  let HZ := insideFromCuts ZL ZU
  apply CompletedLogProductTransfer0405.product
  intro j J
  obtain ⟨i,I⟩ := RationalLogProbe0405.cofinal A AB A1 B1 O HX XL XU J
  obtain ⟨k,K⟩ := RationalLogProbe0405.cofinal A AB A1 B1 O HY YL YU J
  obtain ⟨r,R,B⟩ := RationalLogProbe0405.modulus A AB A1 B1 O HZ ZL ZU J
  obtain ⟨m,M⟩ := ProductChart0405.factorClose X Y R
  let n := max (max i k) m
  obtain ⟨x,P⟩ := RealGrid.supply X n
  obtain ⟨y,Q⟩ := RealGrid.supply Y n
  have IP : i≤n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have KQ : k≤n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have MN : m≤n := Nat.le_max_right _ _
  have U := I x (lower_cutoff IP P)
  have V := K y (lower_cutoff KQ Q)
  have W := B _ (M x y (lower_cutoff MN P) (lower_cutoff MN Q))
  exact ⟨x,y,ReciprocalOrder0330.pointPositive A U.1.1,
    ReciprocalOrder0330.pointPositive A V.1.1,U.2,V.2,W.2⟩

theorem commonChart {X Y : Point} (P : less (rat (atom 0)) X) (Q : less (rat (atom 0)) Y) :
    ∃ (a b : Value) (A : 0<a.v) (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
      (XL : X.L a) (XU : X.U b) (YL : Y.L a) (YU : Y.U b) (ZL : (ProductPoint0405.point X Y).L a) (ZU : (ProductPoint0405.point X Y).U b),
      let O := ChartFreeDirectedFTC.inside_rat A1 B1
      Agree (pair (intrinsic graph O (insideFromCuts XL XU))
        (intrinsic graph O (insideFromCuts YL YU))) (intrinsic graph O (insideFromCuts ZL ZU)) := by
  obtain ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,ZL,ZU⟩ := ProductChart0405.chart P Q (ProductPoint0405.positive P Q)
  exact ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,ZL,ZU,onChart A AB A1 B1 XL XU YL YU ZL ZU⟩

#print axioms onChart
#print axioms commonChart
end CoefficientPole.CompletedLogProduct0405
