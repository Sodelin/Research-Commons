import OrderFreeValueFTC0255
import SignedPointDerivativeUnique0255
set_option autoImplicit false
namespace CoefficientPole.OrderFreeDerivativeUnique0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open MetricChart (Close)
open OrderFreeValueIntegral0255 (integral complete)
open CompletedOffCenterSecant0215 (value)
open SignedQuotient (rate Apart)
open SignedOrderCore (positive mulPos weak)

def IsDerivative (p q : Row) (l k : Nat) (a b : Value) (X A Y Z : Family) : Prop :=
  ∀ j : Int, 0<j → ∃ r : Int, 0<r ∧ ∀ V, Center a b V → Close r Y V → Apart Y V →
    Close j (rate Y (integral p q l k a b X A Y) V (integral p q l k a b X A V)) Z

theorem unique (p q : Row) (l k : Nat) {a b : Value} {X A Y Z : Family} {s P N : Int}
    (O : CutAudit.lt a b) (C : Chart p q l k a b X s P N) (HA : Center a b A) (HY : Center a b Y)
    (D : IsDerivative p q l k a b X A Y Z) : Agree Z (value p q l k a b X Y) := by
  have H (j : Int) (J : 0<j) : Close j Z (value p q l k a b X Y) := by
    have J2 := mulPos (positive 1) J
    obtain ⟨r,R,E⟩ := D _ J2
    obtain ⟨t,T,F⟩ := OrderFreeValueFTC0255.atPoint p q l k (weak O) C HA HY J2
    obtain ⟨v,_,HV,YV,AP,_⟩ := SignedPointDerivativeUnique0255.nonvacuous O HY
      (Int.lt_of_lt_of_le R (Int.le_max_left r t))
    have M := complete p q l k (weak O) C HA HY
    have N := complete p q l k (weak O) C HA HV
    have S := (NamedSecant.quotient HY.1 HY.2.1 M.1 M.2.1 HV.1 HV.2.1 N.1 N.2.1 AP).1
    exact NamedContinuity.join S
      (NamedContinuity.reverse (E _ HV (NamedContinuity.clip R (Int.le_max_left r t) YV) AP))
      (F _ HV (NamedContinuity.clip T (Int.le_max_right r t) YV) AP)
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := H j J
  · exact ⟨n,fun v w V W => (N v w V W).2⟩
  · exact ⟨n,fun v w V W => (N w v W V).1⟩

#print axioms unique
end CoefficientPole.OrderFreeDerivativeUnique0255
