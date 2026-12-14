import PositiveOrdinary
import BarTransfer
import DenseCriterion
set_option autoImplicit false
namespace PositiveOneBar
open ModulusZone (Value)
open RelationalTail (Family Supply)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem dense (ab : CutAudit.lt a b) (support : DenseGauge.Dense G a b)
    (h : PositiveAnchor.Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bar : GaugeBar.Bar a b) : GaugeOrdinary.Conclusion P G a b :=
  PositiveOrdinary.ordinary ab support h s (fun x y _ _ _ => BarTransfer.transfer ab bar x y)

theorem supplied (ab : CutAudit.lt a b) (w : Supply (WindowAddition.window G a b))
    (h : PositiveAnchor.Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (bar : GaugeBar.Bar a b) : GaugeOrdinary.Conclusion P G a b :=
  dense ab (DenseGauge.of_supply w) h s bar

#print axioms dense
#print axioms supplied
end PositiveOneBar
