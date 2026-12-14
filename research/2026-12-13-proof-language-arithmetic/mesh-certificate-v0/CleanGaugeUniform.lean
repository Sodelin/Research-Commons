import GaugeUniform
import CleanOscillation
import RootOscillation
set_option autoImplicit false
namespace CleanGaugeUniform
open ModulusZone (Value)
open RelationalTail
open ReverseLocal (atPoint)
open WindowSlope (le)
open SignedOrderCore (refl)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

theorem adapted (ab : le a b) (h : GaugeWindow.Adapted P G a b)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (osc : WindowOscillation.Uniform G a b) : GaugeOrdinary.Conclusion P G a b :=
  GaugeOrdinary.of_hit ab (sp _ (refl _) ab) (sp _ ab (refl _)) cl cr
    (GaugeWindow.supplied ab h sp) (CleanOscillation.cauchy ab osc)

theorem rootCut : CutShape.IsCut (WindowAddition.window RootOscillation.G
    RootOscillation.zero RootOscillation.one) :=
  CleanCut.cut (WindowAddition.supplied RootOscillation.every)
    (CleanOscillation.cauchy (SignedOrderCore.weak (SignedOrderCore.positive 0))
      (RootOscillation.uniform RootOscillation.zero RootOscillation.one))

#print axioms adapted
#print axioms rootCut
end CleanGaugeUniform
