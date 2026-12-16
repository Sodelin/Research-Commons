import CompletedOffCenterSecant0215
import OrientedCompletedIncrement0225
set_option autoImplicit false
namespace CoefficientPole.CompletedQuotientEndpointRecode0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedContinuity (Center approximate)
open NamedGraph (Agree constant)
open DerivativeSeriesChart0155 (Chart)
open CompletedOffCenterSecant0215 (value completeValue)
open SignedOrderCore (positive mulPos)
open MovingWindow (atom)

/-- The output endpoint respects agreement of names, with no synchronized
    input representatives or equality of the two name families. -/
theorem agreement (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (E : Agree U V) :
    Agree (value p q l k a b X U) (value p q l k a b X V) := by
  apply CofinalSameAgreement0215.agree (completeValue p q l k O C HU).2 (completeValue p q l k O C HV).2
  intro i
  have I := positive i
  have J := mulPos (positive 1) I
  obtain ⟨x,X1,X2,CX⟩ := approximate O C.1 I
  obtain ⟨y,Y1,Y2,CY⟩ := approximate O HU J
  have CYU := NamedContinuity.clip I (show Int.ofNat (i+1) ≤ 2*Int.ofNat (i+1) by omega) CY
  have CVY := NamedContinuity.join HU.1 (NamedContinuity.close_of_agree ⟨E.2,E.1⟩ J) CY
  exact ⟨_,_,⟨i,Nat.le_refl _,x,y,⟨X1,X2⟩,⟨Y1,Y2⟩,CX,CYU,rfl⟩,
    ⟨i,Nat.le_refl _,x,y,⟨X1,X2⟩,⟨Y1,Y2⟩,CX,CVY,rfl⟩,rfl⟩

theorem zero (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (E : Agree U V) :
    Agree (constant (atom 0)) (PrimitiveIncrement.difference (value p q l k a b X V) (value p q l k a b X U)) :=
  let T := completeValue p q l k O C HU
  OrientedCompletedIncrement0225.zero T.1 T.2 (agreement p q l k O C HU HV E)

#print axioms agreement
#print axioms zero
end CoefficientPole.CompletedQuotientEndpointRecode0225
