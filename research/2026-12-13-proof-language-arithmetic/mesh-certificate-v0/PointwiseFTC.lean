import PointBracket
import DenseCriterion
import CleanGaugeUniform
set_option autoImplicit false
namespace PointwiseFTC
open ModulusZone (Value)
open RelationalTail
open ReverseLocal (atPoint)
open WindowSlope (le)
open SignedOrderCore (weak)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem ordinary (ab : CutAudit.lt a b) (h : CenteredGraph.Pointwise P G a b)
    (w : Supply (WindowAddition.window G a b)) (s : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) (osc : WindowOscillation.Uniform G a b)
    (bars : ∀ x y, le a x → le y b → CutAudit.lt x y → GaugeBar.Bar x y)
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, GaugeSupremum.Locate a b (DenseGauge.radius P G a b hj) n) :
    GaugeOrdinary.Conclusion P G a b := by
  have dense := DenseGauge.of_supply w
  have same := CenteredGraph.common ab dense h s bars
  exact CleanGaugeUniform.adapted (weak ab)
    (DenseGauge.adapted (weak ab) (SecantBand.strict same) dense loc) s cl cr osc

theorem fromBrackets (ab : CutAudit.lt a b) (h : PointBracket.AtEvery P G a b)
    (w : Supply (WindowAddition.window G a b)) (s : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) (osc : WindowOscillation.Uniform G a b)
    (bars : ∀ x y, le a x → le y b → CutAudit.lt x y → GaugeBar.Bar x y)
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, GaugeSupremum.Locate a b (DenseGauge.radius P G a b hj) n) :
    GaugeOrdinary.Conclusion P G a b :=
  ordinary ab (PointBracket.pointwise h) w s cl cr osc bars loc

/-- The same interval compactness principle for the mean-value step
also supplies the supported-tag cover; no separate Locate premise. -/
theorem oneBar (ab : CutAudit.lt a b) (h : CenteredGraph.Pointwise P G a b)
    (w : Supply (WindowAddition.window G a b)) (s : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) (osc : WindowOscillation.Uniform G a b)
    (bars : ∀ x y, le a x → le y b → CutAudit.lt x y → GaugeBar.Bar x y) :
    GaugeOrdinary.Conclusion P G a b := by
  have dense := DenseGauge.of_supply w
  have strict := SecantBand.strict (CenteredGraph.common ab dense h s bars)
  apply ordinary ab h w s cl cr osc bars
  intro j hj n
  exact GaugeCompact.locate (weak ab)
    (GaugeBar.finite (weak ab) (DenseGauge.charts ab dense strict hj n)
      (bars a b (SignedOrderCore.refl _) (SignedOrderCore.refl _) ab))

theorem fromBracketsBar (ab : CutAudit.lt a b) (h : PointBracket.AtEvery P G a b)
    (w : Supply (WindowAddition.window G a b)) (s : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) (osc : WindowOscillation.Uniform G a b)
    (bars : ∀ x y, le a x → le y b → CutAudit.lt x y → GaugeBar.Bar x y) :
    GaugeOrdinary.Conclusion P G a b :=
  oneBar ab (PointBracket.pointwise h) w s cl cr osc bars

#print axioms ordinary
#print axioms fromBrackets
#print axioms oneBar
#print axioms fromBracketsBar
end PointwiseFTC
