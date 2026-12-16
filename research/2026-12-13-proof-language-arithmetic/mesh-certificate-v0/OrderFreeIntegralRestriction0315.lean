import OrderFreeFoldSeams0315
import CompletedQuotientChartRecode0250
set_option autoImplicit false
namespace CoefficientPole.OrderFreeIntegralRestriction0315
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open NamedContinuity (Center)
open DerivativeSeriesChart0155 (Chart)
open WindowSlope (le)
open CompletedQuotientMesh0245 (increment)
open OrderFreeValueIntegral0255 (integral complete)
open OrientedValueIntegral0250 (finiteReady)

private theorem ltLe {x y z : Value} (p : CutAudit.lt x y) (q : le y z) : CutAudit.lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact SignedOrderCore.tri f g

private theorem leLt {x y z : Value} (p : le x y) (q : CutAudit.lt y z) : CutAudit.lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact SignedOrderCore.weakStrict f g

theorem inside {a b c d : Value} {F : Family}
    (A : le a c) (B : le d b) (H : Center c d F) : Center a b F := by
  refine ⟨H.1,H.2.1,?_,?_⟩
  · intro x L
    exact H.2.2.1 x (ltLe L A)
  · intro x L
    exact H.2.2.2 x (leLt B L)

/-- The completed integral is local in the chosen chart provided the
    center and endpoints stay in the intersection. Whole-window ordering
    is unnecessary; only containment of the narrower chart is used. -/
theorem restrict (p q : Row) (l k : Nat) {a b c d : Value} {X U V : Family}
    {s P N s' P' N' : Int}
    (O : le a b) (O' : le c d) (A : le a c) (B : le d b)
    (C : Chart p q l k a b X s P N) (C' : Chart p q l k c d X s' P' N')
    (HU : Center c d U) (HV : Center c d V) :
    Agree (integral p q l k c d X U V) (integral p q l k a b X U V) := by
  have U' := inside A B HU
  have V' := inside A B HV
  have F := (complete p q l k O' C' HU HV).2.2
  have G := (complete p q l k O C U' V').2.2
  have S (m : Nat) : Supply (increment p q l k m c d X U V) :=
    PrimitiveIncrement.supply (finiteReady p q l k m O' C' HV).1 (finiteReady p q l k m O' C' HU).1
  have E (m : Nat) : Agree (increment p q l k m a b X U V) (increment p q l k m c d X U V) := by
    have H := (CompletedQuotientChartRecode0250.restrict A B O' C'.1 HU
      (finiteReady p q l k m O C U').2).2.2
    have K := (CompletedQuotientChartRecode0250.restrict A B O' C'.1 HV
      (finiteReady p q l k m O C V').2).2.2
    exact PrimitiveIncrement.congr ⟨K.2,K.1⟩ ⟨H.2,H.1⟩
  exact CofinalCompletedLimitUnique0120.unique
    (fun m => ⟨m,Nat.le_refl _,PrimitiveIncrement.supply (finiteReady p q l k m O C V').1
      (finiteReady p q l k m O C U').1⟩)
    (CompletedQuotientMeshSeams0245.changeSource S E F) G

#print axioms restrict
end CoefficientPole.OrderFreeIntegralRestriction0315
