import CompletedHeightLogBracket0400
import CompletedSignedLogBracket0400
set_option autoImplicit false
namespace CoefficientPole.CompletedExpBridge0400
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le)
open WindowOscillation (InWindow)
open ClosureTag (Inside)
open CutHost (Point less rat)
open MovingWindow (atom)
open RelationalTail (Lower Upper)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open CompletedHeightLogBracket0400 (logPoint)
open SignedOrderCore (weak refl)

structure Tests (a b : Value) (A : 0<a.v) (T X : Point) : Prop where
  left : X.L a
  right : X.U b
  below : ∀ x, ∀ W : InWindow x a b, X.L x → less (logPoint x (ReciprocalOrder0330.pointPositive A W.1)) T
  above : ∀ x, ∀ W : InWindow x a b, X.U x → less T (logPoint x (ReciprocalOrder0330.pointPositive A W.1))

def sourceInside {a b : Value} {A : 0<a.v} {T X : Point} (W : Tests a b A T X) : Inside a b X :=
  ⟨fun _ P => CutAudit.down X.core (weak P) W.left,fun _ P => CutAudit.up X.core (weak P) W.right⟩

theorem fromTests {a b : Value} {A : 0<a.v} {T X : Point} (W : Tests a b A T X) :
    CompletedSignedLogBracket0400.HeightBrackets a b (CutHost.name T) X := by
  apply CompletedSignedLogBracket0400.fromCuts (refl _) (refl _) W.left W.right
  · intro x D L t U
    let C := logPoint x (ReciprocalOrder0330.pointPositive A D.1)
    obtain ⟨p,P,Q⟩ := W.below x D L
    have T0 := ((CutHost.name_exact T).2.2 t).2.mp U
    exact CutAudit.up C.core (weak (CutAudit.separated T.core Q T0)) P
  · intro x D U t L
    let C := logPoint x (ReciprocalOrder0330.pointPositive A D.1)
    obtain ⟨p,P,Q⟩ := W.above x D U
    have T0 := ((CutHost.name_exact T).2.2 t).1.mp L
    exact CutAudit.down C.core (weak (CutAudit.separated T.core T0 P)) Q

theorem readout {a b : Value} {A : 0<a.v} {T X : Point}
    (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
    (O : Inside a b (rat (atom 1))) (W : Tests a b A T X) :
    Agree (intrinsic graph O (sourceInside W)) (CutHost.name T) :=
  CompletedSignedLogBracket0400.agrees A AB A1 B1 O (sourceInside W)
    ⟨(CutHost.name_exact T).1,(CutHost.name_exact T).2.1⟩ (fromTests W)

#print axioms fromTests
#print axioms readout
end CoefficientPole.CompletedExpBridge0400
