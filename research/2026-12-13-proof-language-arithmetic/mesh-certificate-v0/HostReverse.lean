import HostLimit
import ReverseAllWidth
import MetricEquivalence
set_option autoImplicit false
namespace HostReverse
open ModulusZone (Value)
open RelationalTail (Family Supply)
open ReverseLocal (atPoint)
open WindowAddition (window)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore (anti order refl)

variable {A : Type} {D : HostLimit.Host A} {P : Value → Family}
variable {G : Value → Value → Prop} {a b : Value}

def Conclusion (T : HostLimit.Translation D) (P : Value → Family)
    (G : Value → Value → Prop) (a b : Value) :=
  Supply (window G a b) ∧ ∃ x y, HostLimit.Tends D (atPoint P a) x ∧
    HostLimit.Tends D (atPoint P b) y ∧ HostLimit.Tends D (window G a b) (T.sub y x) ∧
    ∀ z, HostLimit.Tends D (window G a b) z → z = T.sub y x

theorem metric (T : HostLimit.Translation D) (sup : HostLimit.Complete D) (ab : le a b)
    (h : MetricProbe.Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (dense : lt a b → DenseGauge.Dense G a b) (bar : lt a b → GaugeBar.Bar a b) :
    Conclusion T P G a b := by
  by_cases pos : a.v*b.d<b.v*a.d
  · exact HostLimit.metric T sup pos (dense pos) h s (bar pos)
  · have deg : AdjacentSplice.Same a b := anti ab (order pos)
    have h' := PrimitiveRate.derivative (MetricProbe.derivative h) s
    exact ⟨fun n => let ⟨z,zl⟩ := ZeroOrdinary.empty (P:=P) (G:=G) deg n
      ; ⟨z,GaugeWindow.inclusion zl⟩,
      HostLimit.realize_reverse T sup (ReverseAllWidth.metric ab h s dense bar)
        (s _ (refl _) ab) (s _ ab (refl _))
        (PositiveOrdinary.primitive h' (refl _) ab) (PositiveOrdinary.primitive h' ab (refl _))⟩

theorem signed (T : HostLimit.Translation D) (sup : HostLimit.Complete D) (ab : le a b)
    (h : SignedQuotient.Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (dense : lt a b → DenseGauge.Dense G a b) (bar : lt a b → GaugeBar.Bar a b) :
    Conclusion T P G a b :=
  metric T sup ab (SignedQuotient.derivative.mp h) s dense bar

theorem canonical (T : HostLimit.Translation D) (sup : HostLimit.Complete D) (ab : le a b)
    (h : CanonicalRate.Derivative P G a b) (s : EndpointTest.Supplied P a b)
    (dense : lt a b → DenseGauge.Dense G a b) (bar : lt a b → GaugeBar.Bar a b) :
    Conclusion T P G a b :=
  signed T sup ab ((MetricEquivalence.canonical s).mp h) s dense bar

#print axioms metric
#print axioms signed
#print axioms canonical
end HostReverse
