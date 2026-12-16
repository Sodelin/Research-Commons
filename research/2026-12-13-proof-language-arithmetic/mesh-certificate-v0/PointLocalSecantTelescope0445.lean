import PointLocalSecantGauge0445
import SignedMidpointStep1915
import BisectionBadPath2155
import ZeroDerivativeUniform0430
set_option autoImplicit false
namespace CoefficientPole.PointLocalSecantTelescope0445
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open NamedGraph (Agree constant)
open RelationalTail (Family mid)
open RealGrid (guess)
open PiecewiseMesh (pair)
open WeightedReal0420 (Cell)
open RateGate (Ready)
open RealMeshReverse0420 (increment)
open PointLocalSecantGauge0445 (Admitted LocalDerivative)
open RealTagTree0420 (Graph Tree)
open MovingWindow (atom)
open ZeroDerivativeUniform0430 (zeroGraph)

theorem splice {G : Graph} {P : Point → Point} {e : Int} (E : 0<e) {x y : Value}
    (A : CompletedGauge.Division (Admitted G P e) x y) (XY : lt x y) :
    ∃ H S : Family, Tree G 1 (rat x) (rat y) S ∧ Ready H ∧
      Agree H (increment P (rat x) (rat y)) ∧ Cell E (guess (rat x)) (guess (rat y)) H S := by
  induction A with
  | @leaf x y L =>
    obtain ⟨T,V,F,TG,G0,C⟩ := L XY
    have a := RealGrid.ready (P (rat x))
    have b := RealGrid.ready (P (rat y))
    have R : Ready (increment P (rat x) (rat y)) :=
      ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.below b.2 a.2⟩
    have U := CutHost.embed.mpr XY
    exact ⟨_,_,Tree.leaf U F TG G0,R,⟨R.2,R.2⟩,
      WeightedReal0420.ofRate E a.1 b.1 (RealGrid.supply V) (WindowRate.wide U) (NamedContinuity.reverse C)⟩
  | @split x y _ _ L R =>
    let m := mid x y
    have H := SignedMidpointStep.halves XY
    obtain ⟨A,S,T,RA,AI,AC⟩ := L H.1
    obtain ⟨B,U,V,RB,BI,BC⟩ := R H.2
    have x0 := RealGrid.ready (P (rat x))
    have m0 := RealGrid.ready (P (rat m))
    have y0 := RealGrid.ready (P (rat y))
    exact ⟨pair A B,pair S U,Tree.join T V,⟨PiecewiseMesh.supply.mpr ⟨RA.1,RB.1⟩,PiecewiseMesh.close RA.2 RB.2⟩,
      NamedGraph.trans (PiecewiseMesh.supply.mpr
        ⟨PrimitiveIncrement.supply m0.1 x0.1,PrimitiveIncrement.supply y0.1 m0.1⟩)
        (DirectedWindowCalculus.pair_agree AI BI) (DirectedWindowCalculus.cocycle_names x0 m0 y0),
      WeightedReal0420.join E (RealGrid.supply (rat m))
        (WeightedReal0420.ordered (WindowRate.wide (CutHost.embed.mpr H.1)))
        (WeightedReal0420.ordered (WindowRate.wide (CutHost.embed.mpr H.2))) AC BC⟩

/-- Pointwise zero derivative implies agreement of the two actual
    endpoint value names under an explicit rational bisection bar.
    The error ledger does not turn a local radius into a uniform one. -/
theorem flat {P : Point → Point} {a b : Value} (AB : lt a b)
    (B : GaugeBar.Bar a b) (D : LocalDerivative zeroGraph P a b) :
    Agree (guess (P (rat a))) (guess (P (rat b))) := by
  apply ZeroDerivativeUniform0430.cancel
  change Agree (increment P (rat a) (rat b)) (constant (atom 0))
  have H (j : Int) (J : 0<j) :
      MetricChart.Close j (increment P (rat a) (rat b)) (constant (atom 0)) := by
    obtain ⟨K,K0,W⟩ := WeightedReal0420.namedBox a b
    have J2 : 0<2*j := Int.mul_pos (by decide) J
    have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
    let e := (2*(2*(2*(2*j))))*(K+K)+1
    have E : 0<e := Int.add_pos_of_nonneg_of_pos
      (Int.mul_nonneg
        (Int.mul_nonneg (by decide) (Int.mul_nonneg (by decide) (Int.le_of_lt J4)))
        (Int.add_nonneg (Int.le_of_lt K0) (Int.le_of_lt K0))) (by decide)
    obtain ⟨H,S,T,R,I,C⟩ := splice E
      (PointLocalSecantGauge0445.divide (Int.le_of_lt AB) B D (fun _ _ => ⟨_,rfl⟩) E) AB
    have RS := RealTagTree0420.complete T
    have IW := W (rat a) (rat b)
      (ChartFreeDirectedFTC.inside_rat (SignedOrderCore.refl _) (Int.le_of_lt AB))
      (ChartFreeDirectedFTC.inside_rat (Int.le_of_lt AB) (SignedOrderCore.refl _))
    have V := WeightedReal0420.closeCell E J4 C (RealGrid.supply (rat a)) (RealGrid.supply (rat b))
      (WeightedReal0420.ordered (WindowRate.wide (CutHost.embed.mpr AB))) IW R.2 RS.2 (Int.le_refl e)
    have Z := NamedContinuity.close_of_agree (ZeroDerivativeUniform0430.zeroScore T) J4
    exact NamedContinuity.join R.1
      (NamedContinuity.close_of_agree (show Agree _ _ from ⟨I.2,I.1⟩) J2)
      (NamedContinuity.join RS.1 V Z)
  exact ⟨fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun x y X Y => (N x y X Y).2⟩,
    fun j J => let ⟨n,N⟩ := H j J; ⟨n,fun y x Y X => (N x y X Y).1⟩⟩

/-- Classical discharge of the explicit compactness certificate,
    kept separate for the axiom audit. -/
theorem flatClassical {P : Point → Point} {a b : Value} (AB : lt a b)
    (D : LocalDerivative zeroGraph P a b) :
    Agree (guess (P (rat a))) (guess (P (rat b))) :=
  flat AB (BisectionBadPath2155.classical_bar a b) D

#print axioms flatClassical
#print axioms splice
#print axioms flat
end CoefficientPole.PointLocalSecantTelescope0445
