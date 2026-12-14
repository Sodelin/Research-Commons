import IntrinsicGauge
import DerivativeLock
set_option autoImplicit false
namespace CorrectGauge
open ModulusZone (Value)
open RelationalTail (Family Lower Upper)
open CutAudit (lt Core)
open WindowSlope (le)
variable {a b : Value} {P : Value → Family}
variable {D : (Value → Prop) → (Value → Prop) → Family → Prop}

theorem canonical (h : CompletedGauge.Derivative P D a b) :
    CompletedGauge.Derivative P (DerivativeLock.Correct P a b) a b := by
  apply DerivativeLock.complete
  intro L U c lo hi
  obtain ⟨X,F,M,sx,cx,v,sf,cf,sm,cm,_,f,l⟩ := h L U c lo hi
  exact ⟨M,X,F,sx,cx,v,sf,cf,sm,cm,f,l⟩

theorem criterion (ab : lt a b) (bar : GaugeBar.Bar a b)
    (h : CompletedGauge.Derivative P D a b) (s : EndpointTest.Supplied P a b)
    (p : Value) :
    (IntrinsicGauge.Low (DerivativeLock.Correct P a b) a b p ↔ Lower (GaugeWindow.increment P a b) p) ∧
    (IntrinsicGauge.High (DerivativeLock.Correct P a b) a b p ↔ Upper (GaugeWindow.increment P a b) p) :=
  IntrinsicGauge.criterion (SignedOrderCore.weak ab) bar (canonical h) s
    (DerivativeLock.ordered ab s h) p

theorem cut (ab : lt a b) (bar : GaugeBar.Bar a b)
    (h : CompletedGauge.Derivative P D a b) (s : EndpointTest.Supplied P a b) :
    Core (IntrinsicGauge.Low (DerivativeLock.Correct P a b) a b)
      (IntrinsicGauge.High (DerivativeLock.Correct P a b) a b) ∧
    (∃ r, IntrinsicGauge.Low (DerivativeLock.Correct P a b) a b r) ∧
    (∃ r, IntrinsicGauge.High (DerivativeLock.Correct P a b) a b r) :=
  IntrinsicGauge.cut (SignedOrderCore.weak ab) bar (canonical h) s (DerivativeLock.ordered ab s h)

#print axioms canonical
#print axioms criterion
#print axioms cut
end CorrectGauge
