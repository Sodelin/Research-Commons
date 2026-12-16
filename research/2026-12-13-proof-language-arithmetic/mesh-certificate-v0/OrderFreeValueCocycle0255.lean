import OrderFreeValueIntegral0255
import TubeUniqueness
import CompletedQuotientMeshSeams0245
set_option autoImplicit false
namespace CoefficientPole.OrderFreeValueCocycle0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open OrientedValueIntegral0250 (finiteReady)
open OrderFreeValueIntegral0255 (integral complete)
open CompletedQuotientMesh0245 (increment)
open PiecewiseMesh (pair)

theorem seam (p q : Row) (l k : Nat) {a b : Value} {X U V W : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (HW : Center a b W) :
    Agree (pair (integral p q l k a b X U V) (integral p q l k a b X V W))
      (integral p q l k a b X U W) ∧
    MovingSeam.PlusCuts (integral p q l k a b X U V) (integral p q l k a b X V W)
      (integral p q l k a b X U W) := by
  have F (m : Nat) := finiteReady p q l k m O C HU
  have G (m : Nat) := finiteReady p q l k m O C HV
  have H (m : Nat) := finiteReady p q l k m O C HW
  obtain ⟨AS,AC,K⟩ := complete p q l k O C HU HV
  obtain ⟨BS,BC,L⟩ := complete p q l k O C HV HW
  obtain ⟨DS,_,T⟩ := complete p q l k O C HU HW
  have P (m : Nat) : Supply (pair (increment p q l k m a b X U V)
      (increment p q l k m a b X V W)) :=
    PiecewiseMesh.supply.mpr ⟨PrimitiveIncrement.supply (G m).1 (F m).1,
      PrimitiveIncrement.supply (H m).1 (G m).1⟩
  have E (m : Nat) := (TubeSlope.compose (F m) (G m) (H m)).1
  have Q := CompletedQuotientMeshSeams0245.changeSource P (fun m => ⟨(E m).2,(E m).1⟩)
    (CompletedQuotientMeshSeams0245.pairConverges K L)
  have AG := CofinalCompletedLimitUnique0120.unique
    (fun m => ⟨m,Nat.le_refl _,PrimitiveIncrement.supply (H m).1 (F m).1⟩) Q T
  refine ⟨AG,fun j => ?_⟩
  have S := PiecewiseMesh.supply.mpr ⟨AS,BS⟩
  have R := FixedSorted.both S DS AG j
  have P' := PiecewiseMesh.addition S (PiecewiseMesh.close AC BC) j
  exact ⟨R.1.symm.trans P'.1,R.2.symm.trans P'.2⟩

theorem incrementIdentity (p q : Row) (l k : Nat) {a b : Value} {X A U V : Family}
    {s P N : Int} (O : le a b) (C : Chart p q l k a b X s P N)
    (HA : Center a b A) (HU : Center a b U) (HV : Center a b V) :
    Agree (PrimitiveIncrement.difference (integral p q l k a b X A V) (integral p q l k a b X A U))
      (integral p q l k a b X U V) := by
  obtain ⟨AS,AC,_⟩ := complete p q l k O C HA HU
  obtain ⟨BS,BC,_⟩ := complete p q l k O C HU HV
  obtain ⟨DS,DC,_⟩ := complete p q l k O C HA HV
  exact TubeSlope.subtract ⟨AS,AC⟩ ⟨BS,BC⟩ ⟨DS,DC⟩
    (fun t => ((seam p q l k O C HA HU HV).2 t).1)

#print axioms seam
#print axioms incrementIdentity
end CoefficientPole.OrderFreeValueCocycle0255
