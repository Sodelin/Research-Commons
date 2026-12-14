import AnchoredMean
import DenseCriterion
import CleanGaugeUniform
set_option autoImplicit false
namespace DenseAnchoredFTC
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail
open ReverseLocal (atPoint)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem adapted (ab : le a b) (h : AnchoredMean.Anchored P G a b)
    (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → CutAudit.lt x y → GaugeBar.Bar x y)
    (dense : DenseGauge.Dense G a b)
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, GaugeSupremum.Locate a b (DenseGauge.radius P G a b hj) n) :
    GaugeWindow.Adapted P G a b :=
  DenseGauge.adapted ab (SecantBand.strict (AnchoredMean.common h s bars)) dense loc

theorem ordinary (ab : le a b) (h : AnchoredMean.Anchored P G a b)
    (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → CutAudit.lt x y → GaugeBar.Bar x y)
    (window : Supply (WindowAddition.window G a b))
    (loc : ∀ j : Int, ∀ hj : 0<j, ∀ n, GaugeSupremum.Locate a b (DenseGauge.radius P G a b hj) n)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) (osc : WindowOscillation.Uniform G a b) :
    GaugeOrdinary.Conclusion P G a b :=
  CleanGaugeUniform.adapted ab (adapted ab h s bars (DenseGauge.of_supply window) loc) s cl cr osc

#print axioms adapted
#print axioms ordinary
end DenseAnchoredFTC
