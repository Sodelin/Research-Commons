import SecantBand
import GaugeBar
import CleanGaugeUniform
set_option autoImplicit false
namespace BandGauge
open ModulusZone (Value)
open RelationalTail
open AdjacentSplice (Sat)
open WindowSlope (le)
open ReverseLocal (atPoint)

variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

/-- Supply of completed-point charts comes from the common local bands;
    only the explicit logical premise is used to obtain locatedness. -/
theorem adaptedEM (ab : le a b) (bands : SecantBand.Common P G a b)
    (tags : ∀ t, le a t → le t b → ∃ y, Sat G t y)
    (em : ∀ p : Prop, p ∨ ¬p) :
    GaugeWindow.Adapted P G a b :=
  StrictGauge.adapted ab (SecantBand.strict bands) tags
    (fun _ _ _ => GaugeSupremum.from_em em)

/-- Binary compactness gives an alternative to excluded middle. -/
theorem adaptedBar (ab : le a b) (bands : SecantBand.Common P G a b)
    (tags : ∀ t, le a t → le t b → ∃ y, Sat G t y)
    (bar : GaugeBar.Bar a b) :
    GaugeWindow.Adapted P G a b := by
  have h := SecantBand.strict bands
  apply StrictGauge.adapted ab h tags
  intro j hj n
  exact GaugeCompact.locate ab (GaugeBar.finite ab (StrictGauge.charts ab h hj n) bar)

theorem ordinaryEM (ab : le a b) (bands : SecantBand.Common P G a b)
    (tags : ∀ t, le a t → le t b → ∃ y, Sat G t y)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (osc : WindowOscillation.Uniform G a b) (em : ∀ p : Prop, p ∨ ¬p) :
    GaugeOrdinary.Conclusion P G a b :=
  CleanGaugeUniform.adapted ab (adaptedEM ab bands tags em) sp cl cr osc

theorem ordinaryBar (ab : le a b) (bands : SecantBand.Common P G a b)
    (tags : ∀ t, le a t → le t b → ∃ y, Sat G t y)
    (sp : EndpointTest.Supplied P a b) (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (osc : WindowOscillation.Uniform G a b) (bar : GaugeBar.Bar a b) :
    GaugeOrdinary.Conclusion P G a b :=
  CleanGaugeUniform.adapted ab (adaptedBar ab bands tags bar) sp cl cr osc

#print axioms adaptedEM
#print axioms adaptedBar
#print axioms ordinaryEM
#print axioms ordinaryBar
end BandGauge
