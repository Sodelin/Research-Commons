import ReflectedRangeFTC0435
set_option autoImplicit false
namespace CoefficientPole.ReflectedExpIntegral0435
open CutHost (Point less sub)
open ModulusZone (Value)
open RealTagTree0420 (Graph)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative integral)
open ExpReflectedDerivative0435 (reflect reflectedExp derivativeGraph tests)
open ReflectedRangeFTC0435 (reflectedGraph reflectedPrimitive)

theorem doubleReflect (T : Point) : CutHost.Same (reflect (reflect T)) T := by
  intro p
  have A := tests (reflect T) (OrientedCut.neg p)
  have B := tests T p
  rw [OrientedCut.involution] at A
  exact ⟨A.1.trans B.2,A.2.trans B.1⟩

def expGraph (T V : Point) : Prop := V=reflectedExp T
def primitive : Point → Point := reflectedPrimitive reflectedExp

theorem derivative (l u : Value) : UniformDerivative expGraph primitive l u := by
  have R := ReflectedRangeFTC0435.uniform (ExpReflectedDerivative0435.uniform l u)
  intro e E
  obtain ⟨m,M,H⟩ := R e E
  refine ⟨m,M,fun T A B V HT HA HB AB HV CA CB => ?_⟩
  have V0 : V = reflect (reflect (reflectedExp T)) :=
    HV.trans (CutHost.extensional _ _ (doubleReflect (reflectedExp T))).symm
  exact H T A B V HT HA HB AB ⟨reflect (reflectedExp T),rfl,V0⟩ CA CB

def support {X Y : Point} : GenericUniformFTC0430.RationalSupport expGraph X Y :=
  fun t _ _ => ⟨reflectedExp (CutHost.rat t),rfl⟩

/-- Riemann integration of exp(-t) yields the actual difference
    between endpoint values of its reflected (negative) primitive. -/
theorem actual {l u : Value} {X Y : Point} (HX : HeightWindow l u X)
    (HY : HeightWindow l u Y) (XY : less X Y) :
    CutHost.Same (integral (derivative l u) HX HY XY support)
      (sub (reflect (reflectedExp Y)) (reflect (reflectedExp X))) :=
  GenericUniformFTC0430.actual (derivative l u) HX HY XY support

#print axioms doubleReflect
#print axioms derivative
#print axioms actual
end CoefficientPole.ReflectedExpIntegral0435
