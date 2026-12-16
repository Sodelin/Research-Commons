import GenericUniformFTC0430
set_option autoImplicit false
namespace CoefficientPole.CompletedIntegralSplice0430
open CutHost (Point less)
open ModulusZone (Value)
open ExpUniform0420 (HeightWindow)
open RealTagTree0420 (Graph)
open GenericUniformFTC0430 (UniformDerivative RationalSupport)
open CompletedMeshIntegral0425 (readings)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open RealGrid (guess)
open PrimitiveIncrement (difference)
open RealMeshReverse0420 (increment)

private theorem between {l u : Value} {X Y Z : Point}
    (HX : HeightWindow l u X) (HZ : HeightWindow l u Z)
    (XY : less X Y) (YZ : less Y Z) : HeightWindow l u Y :=
  ⟨fun C => HX.1 (CutHost.trans XY C),fun C => HZ.2 (CutHost.trans C YZ)⟩

/-- Actual completed integrals splice at an arbitrary completed interior
    point. Support on the entire interval suffices, with no separate
    sampler for either side. -/
theorem splice {G : Graph} {P : Point → Point} {l u : Value} {X Y Z : Point}
    (D : UniformDerivative G P l u) (HX : HeightWindow l u X) (HZ : HeightWindow l u Z)
    (XY : less X Y) (YZ : less Y Z) (S : RationalSupport G X Z) :
    Agree (pair (readings G X Y) (readings G Y Z)) (readings G X Z) := by
  have HY := between HX HZ XY YZ
  have A := GenericUniformFTC0430.ready D HX HY XY (fun t C E => S t C (CutHost.trans E YZ))
  have B := GenericUniformFTC0430.ready D HY HZ YZ (fun t C E => S t (CutHost.trans XY C) E)
  have C := GenericUniformFTC0430.ready D HX HZ (CutHost.trans XY YZ) S
  have x := RealGrid.ready (P X)
  have y := RealGrid.ready (P Y)
  have z := RealGrid.ready (P Z)
  have L := DirectedWindowCalculus.pair_agree A.2 B.2
  have M := NamedGraph.trans (PiecewiseMesh.supply.mpr
    ⟨PrimitiveIncrement.supply y.1 x.1,PrimitiveIncrement.supply z.1 y.1⟩)
    L (DirectedWindowCalculus.cocycle_names x y z)
  exact NamedGraph.trans (PrimitiveIncrement.supply z.1 x.1) M ⟨C.2.2,C.2.1⟩

/-- Two completed primitives with the same uniformly represented
    derivative have equal increments; no arbitrary constant is chosen. -/
theorem primitiveIncrements {G : Graph} {P Q : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative G P l u) (E : UniformDerivative G Q l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) (XY : less X Y)
    (S : RationalSupport G X Y) : Agree (increment P X Y) (increment Q X Y) := by
  have A := GenericUniformFTC0430.ready D HX HY XY S
  have B := GenericUniformFTC0430.ready E HX HY XY S
  exact NamedGraph.trans A.1.1 ⟨A.2.2,A.2.1⟩ B.2

#print axioms splice
#print axioms primitiveIncrements
end CoefficientPole.CompletedIntegralSplice0430
