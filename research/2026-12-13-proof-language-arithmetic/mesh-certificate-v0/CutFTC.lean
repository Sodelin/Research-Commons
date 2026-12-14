import CutSub
import HostReverse
import LevelIntegral
set_option autoImplicit false
namespace CutFTC
open ModulusZone (Value)
open RelationalTail (Family Supply)
open SignedOrderCore (refl)
open WindowSlope (le)
open CutAudit (lt)
open ReverseLocal (atPoint)
open CutHost (Point Same value sub Represents)
variable {P : Value → Family} {G : Value → Value → Prop} {a b : Value}

def Conclusion (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∃ (ca : CutShape.IsCut (atPoint P a)) (cb : CutShape.IsCut (atPoint P b))
    (ci : CutShape.IsCut (WindowAddition.window G a b)),
    Same (value ci) (sub (value cb) (value ca))

private theorem represents {F : Family} (c : CutShape.IsCut F) : Represents F (value c) :=
  fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem metric (ab : le a b) (h : MetricProbe.Derivative P G a b)
    (s : EndpointTest.Supplied P a b) (dense : lt a b → DenseGauge.Dense G a b)
    (bar : lt a b → GaugeBar.Bar a b) : Conclusion P G a b := by
  have c := ReverseAllWidth.metric ab h s dense bar
  have h' := PrimitiveRate.derivative (MetricProbe.derivative h) s
  have sa := s a (refl _) ab
  have sb := s b ab (refl _)
  have ca := CleanCut.cut sa (PositiveOrdinary.primitive h' (refl _) ab)
  have cb := CleanCut.cut sb (PositiveOrdinary.primitive h' ab (refl _))
  exact ⟨ca,cb,c.2.1,CutHost.reverse c sa sb (represents ca) (represents cb)⟩

theorem signed (ab : le a b) (h : SignedQuotient.Derivative P G a b)
    (s : EndpointTest.Supplied P a b) (dense : lt a b → DenseGauge.Dense G a b)
    (bar : lt a b → GaugeBar.Bar a b) : Conclusion P G a b :=
  metric ab (SignedQuotient.derivative.mp h) s dense bar

theorem canonical (ab : le a b) (h : CanonicalRate.Derivative P G a b)
    (s : EndpointTest.Supplied P a b) (dense : lt a b → DenseGauge.Dense G a b)
    (bar : lt a b → GaugeBar.Bar a b) : Conclusion P G a b :=
  signed ab ((MetricEquivalence.canonical s).mp h) s dense bar

theorem approximated {F : Value → Family} (ab : le a b) (d : ReadingLevels.Valid F a b)
    (c : ReadingLevels.Local F a b) (bar : GaugeBar.Bar a b) :
    ∃ X : Point, Represents (ReadingLevels.rows F a b) X :=
  let w := LevelIntegral.cut ab bar d c
  ⟨value w,represents w⟩

#print axioms metric
#print axioms signed
#print axioms canonical
#print axioms approximated
end CutFTC
