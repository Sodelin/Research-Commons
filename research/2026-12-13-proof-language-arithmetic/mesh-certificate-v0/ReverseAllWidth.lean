import MetricProbe
import CanonicalRate
import PositiveOneBar
set_option autoImplicit false
namespace ReverseAllWidth
open ModulusZone (Value)
open RelationalTail (Family)
open SignedOrderCore (refl anti order)
open WindowSlope (le)
open CutAudit (lt)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem metric (ab : le a b) (h : MetricProbe.Derivative P G a b)
    (s : EndpointTest.Supplied P a b)
    (support : lt a b → DenseGauge.Dense G a b) (bar : lt a b → GaugeBar.Bar a b) :
    GaugeOrdinary.Conclusion P G a b := by
  by_cases pos : a.v*b.d < b.v*a.d
  · exact MetricProbe.ordinary pos (support pos) h s (bar pos)
  · exact ZeroOrdinary.zero (anti ab (order pos)) (s a (refl _) ab)
      (PositiveOrdinary.primitive (PrimitiveRate.derivative (MetricProbe.derivative h) s) (refl _) ab)

theorem canonical (ab : le a b) (h : CanonicalRate.Derivative P G a b)
    (s : EndpointTest.Supplied P a b)
    (support : lt a b → DenseGauge.Dense G a b) (bar : lt a b → GaugeBar.Bar a b) :
    GaugeOrdinary.Conclusion P G a b := by
  have H := PrimitiveRate.derivative (CanonicalRate.realize h s) s
  by_cases pos : a.v*b.d < b.v*a.d
  · exact PositiveOneBar.dense pos (support pos) H s (bar pos)
  · exact ZeroOrdinary.zero (anti ab (order pos)) (s a (refl _) ab)
      (PositiveOrdinary.primitive H (refl _) ab)

#print axioms metric
#print axioms canonical
end ReverseAllWidth
