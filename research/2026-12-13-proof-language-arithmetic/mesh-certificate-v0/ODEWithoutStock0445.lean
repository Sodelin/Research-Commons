import ODEStockUniqueness0440
import SelfODEStockGlobal0445
set_option autoImplicit false
namespace CoefficientPole.ODEWithoutStock0445
open CutHost (Point rat less)
open ModulusZone (Value)
open MovingWindow (atom)
open ExpUniform0420 (HeightWindow)
open CompletedDeductiveExp0400 (exp)
open GenericUniformFTC0430 (UniformDerivative)
open ODEUniformUniqueness0440 (selfGraph)
open UniformProductRule0440 (OnBound)

theorem boundsOrdered {l u : Value} {X : Point} (W : HeightWindow l u X) :
    WindowSlope.le l u := by
  apply Int.le_of_not_gt
  intro H
  have U : less (rat u) (rat l) := CutHost.left.mpr H
  exact (CutHost.cotrans U X).elim W.2 W.1

/-- The only result needed from the cover construction is a single
    eventual bound; neither its finite covering data nor memberwise
    sampling choices become hypotheses of the IVP theorem. -/
theorem fromCover {F : Point → Point} {l u : Value} {T : Point}
    (D : UniformDerivative (selfGraph F) F l u)
    (S : WindowSlope.le l u → ∃ M : Int, 0<M ∧ OnBound M F l u)
    (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T)
    (I : CutHost.Same (F (rat (atom 0))) (rat (atom 1))) : F T = exp T :=
  ODEStockUniqueness0440.unique ⟨I,D,S (boundsOrdered H0)⟩ H0 HT

theorem exactFlowFromCover {F : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative (selfGraph F) F l u)
    (S : WindowSlope.le l u → ∃ M : Int, 0<M ∧ OnBound M F l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) :
    F Y = ProductPoint0405.point (exp (CutHost.sub Y X)) (F X) := by
  obtain ⟨M,MP,B⟩ := S (boundsOrdered HX)
  have U : UniformProductRule0440.UniformContinuous F l u := by
    intro j J
    exact UniformDerivativeContinuity0440.uniform D (fun T _ => ⟨F T,rfl⟩) (Int.le_of_lt MP)
      (fun T V WT TV => by change V=F T at TV; subst V; exact B T WT) J
  exact IntegratingFactor0435.flow (phase:=id)
    (ODEUniformUniqueness0440.productZero MP B U D) HX HY

theorem collapsed {F : Point → Point} {l u : Value}
    (O : WindowSlope.le l u) (E : ¬CutAudit.lt l u) :
    ∃ M : Int, 0<M ∧ OnBound M F l u := by
  have R : rat l = rat u := CutHost.extensional _ _ (SignedLogRepresented0350.rationalSame
    (Int.le_antisymm O (Int.le_of_not_gt E)))
  let P := F (rat l)
  obtain ⟨a,A⟩ := P.left
  obtain ⟨b,B⟩ := P.right
  have I : ClosureTag.Inside a b P :=
    ⟨fun _ Z => CutAudit.down P.core (Int.le_of_lt Z) A,
      fun _ Z => CutAudit.up P.core (Int.le_of_lt Z) B⟩
  obtain ⟨M,MP,W⟩ := WeightedReal0420.namedBox a b
  refine ⟨M,MP,fun T Q => ?_⟩
  have T0 : T = rat l := CutHost.extensional _ _ (CutHost.tight Q.1 (by rw [R]; exact Q.2))
  subst T
  obtain ⟨n,N,_⟩ := W P P I I
  exact ⟨n,N⟩

theorem automaticStock {F : Point → Point} {l u : Value}
    (D : UniformDerivative (selfGraph F) F l u) (O : WindowSlope.le l u) :
    ∃ M : Int, 0<M ∧ OnBound M F l u := by
  by_cases E : l.v*u.d < u.v*l.d
  · obtain ⟨M,M0,B⟩ := SelfODEStockGlobal0445.stock D E
    exact ⟨M+1,Int.add_pos_of_nonneg_of_pos M0 (by decide),
      ODEUniformUniqueness0440.boundMono (Int.le_add_of_nonneg_right (by decide)) B⟩
  · exact collapsed O E

/-- The completed uniform equation, rather than a supplied size bound or
    separate continuity certificate, forces this explicit flow law. -/
theorem exactFlow {F : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative (selfGraph F) F l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) :
    F Y = ProductPoint0405.point (exp (CutHost.sub Y X)) (F X) :=
  exactFlowFromCover D (automaticStock D) HX HY

theorem unique {F : Point → Point} {l u : Value} {T : Point}
    (D : UniformDerivative (selfGraph F) F l u)
    (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T)
    (I : CutHost.Same (F (rat (atom 0))) (rat (atom 1))) : F T = exp T :=
  fromCover D (automaticStock D) H0 HT I

#print axioms boundsOrdered
#print axioms collapsed
#print axioms fromCover
#print axioms exactFlowFromCover
#print axioms automaticStock
#print axioms exactFlow
#print axioms unique
end CoefficientPole.ODEWithoutStock0445
