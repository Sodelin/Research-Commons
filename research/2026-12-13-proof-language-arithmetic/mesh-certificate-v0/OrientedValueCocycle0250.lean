import OrientedValueIntegral0250
import CompletedQuotientMeshSeams0245
set_option autoImplicit false
namespace CoefficientPole.OrientedValueCocycle0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open OrientedJointQuotientFTC0225 (Orientation)
open OrientedValueIntegral0250 (read ready finiteReady)
open CompletedQuotientMesh0245 (increment)
open PiecewiseMesh (pair)

theorem seam (p q : Row) (l k : Nat) {a b : Value} {X U V W : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (HW : Center a b W) (UV : Orientation U V) (VW : Orientation V W) (UW : Orientation U W) :
    Agree (pair (read p q l k a b X UV) (read p q l k a b X VW))
      (read p q l k a b X UW) ∧
    MovingSeam.PlusCuts (read p q l k a b X UV) (read p q l k a b X VW)
      (read p q l k a b X UW) := by
  have F (m : Nat) := finiteReady p q l k m O C HU
  have G (m : Nat) := finiteReady p q l k m O C HV
  have H (m : Nat) := finiteReady p q l k m O C HW
  have A := ready p q l k O C HU HV UV
  have B := ready p q l k O C HV HW VW
  have D := ready p q l k O C HU HW UW
  have Z := fun (j : Int) (J : 0 < j) => OrientedValueIntegral0250.uniform p q l k O C J
  have K : CompletedConvergenceAlias0110.Converges
      (fun m => increment p q l k m a b X U V) (read p q l k a b X UV) := by
    intro j J
    obtain ⟨d,L⟩ := Z j J
    exact ⟨d,fun m M => L m M U V HU HV UV⟩
  have L : CompletedConvergenceAlias0110.Converges
      (fun m => increment p q l k m a b X V W) (read p q l k a b X VW) := by
    intro j J
    obtain ⟨d,T⟩ := Z j J
    exact ⟨d,fun m M => T m M V W HV HW VW⟩
  have T : CompletedConvergenceAlias0110.Converges
      (fun m => increment p q l k m a b X U W) (read p q l k a b X UW) := by
    intro j J
    obtain ⟨d,E⟩ := Z j J
    exact ⟨d,fun m M => E m M U W HU HW UW⟩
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
  have S := PiecewiseMesh.supply.mpr ⟨A.1,B.1⟩
  have R := FixedSorted.both S D.1 AG j
  have P' := PiecewiseMesh.addition S (PiecewiseMesh.close A.2 B.2) j
  exact ⟨R.1.symm.trans P'.1,R.2.symm.trans P'.2⟩

#print axioms seam
end CoefficientPole.OrientedValueCocycle0250
