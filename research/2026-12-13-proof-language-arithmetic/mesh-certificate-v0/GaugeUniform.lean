import GaugeOrdinary
import WindowOscillation
set_option autoImplicit false
namespace GaugeUniform
open ModulusZone (Value)
open OrderedNames RelationalTail
open ReverseLocal (atPoint)
open WindowSlope (le)
open SignedOrderCore (refl)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem adapted (ab : le a b) (h : GaugeWindow.Adapted P G a b)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (osc : WindowOscillation.Uniform G a b) : GaugeOrdinary.Conclusion P G a b :=
  GaugeOrdinary.of_hit ab (sp _ (refl _) ab) (sp _ ab (refl _)) cl cr
    (GaugeWindow.supplied ab h sp) (WindowOscillation.cauchy ab osc)

#print axioms adapted
end GaugeUniform
