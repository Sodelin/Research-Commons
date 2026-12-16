import RealMeshReverse0420
import RealFineClose0420
import ExpSecantUniform0420
set_option autoImplicit false
namespace CoefficientPole.RealExpMesh0420
open CutHost (Point less)
open RelationalTail (Family)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open RealGrid (guess Tagged)
open ExpUniform0420 (HeightWindow)
open CompletedDeductiveExp0400 (exp)
open RealMeshReverse0420 (increment)
open WeightedReal0420 (Cell)

private theorem middle {l u : ModulusZone.Value} {A B C : Point}
    (QA : HeightWindow l u A) (QC : HeightWindow l u C)
    (AB : less A B) (BC : less B C) : HeightWindow l u B :=
  ⟨fun P => QA.1 (CutHost.trans AB P),fun P => QC.2 (CutHost.trans P BC)⟩

private theorem tagBound {l u : ModulusZone.Value} {A T B : Point}
    (QA : HeightWindow l u A) (QB : HeightWindow l u B)
    (H : Tagged A T B) : HeightWindow l u T := by
  have TA : ¬less T A := fun ⟨p,U,L⟩ => T.core.apart p (H.1 p L) U
  have BT : ¬less B T := fun ⟨p,U,L⟩ => T.core.apart p L (H.2 p U)
  exact ⟨fun P => (CutHost.cotrans P A).elim TA QA.1,
    fun P => (CutHost.cotrans P B).elim QB.2 BT⟩

/-- A single fineness threshold for an entire bounded interval, with
    arbitrary completed endpoints, tags and finite tree shape. Result:
    completed exp-increment and exp-tag scores have coordinated
    witnesses with error at most total width / e. -/
theorem uniformMesh (l u : ModulusZone.Value) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ X Y S,
      HeightWindow l u X → HeightWindow l u Y →
      RealTagTree0420.Tree (fun T V => V = exp T) m X Y S →
      ∃ H : Family, RateGate.Ready H ∧ Agree H (increment exp X Y) ∧
        Cell E (guess X) (guess Y) H S := by
  obtain ⟨m,M,C⟩ := ExpSecantUniform0420.uniform l u E
  refine ⟨m,M,fun X Y S QX QY h => ?_⟩
  induction h with
  | @leaf A B T V AB F T0 G0 =>
    change V = exp T at G0
    subst V
    have a := RealGrid.ready (exp A)
    have b := RealGrid.ready (exp B)
    let r : RateGate.Ready (increment exp A B) :=
      ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.below b.2 a.2⟩
    have N := RealFineClose0420.ends M AB F T0
    exact ⟨_,r,⟨r.2,r.2⟩,WeightedReal0420.ofRate E a.1 b.1 (RealGrid.supply (exp T))
      (WindowRate.wide AB) (NamedContinuity.reverse (C T A B (tagBound QX QY T0) QX QY (.inl AB) N.1 N.2))⟩
  | @join A B C0 S U t v p q =>
    have AB := RealTagTree0420.ordered t
    have BC := RealTagTree0420.ordered v
    have QB := middle QX QY AB BC
    obtain ⟨H,R,HI,C1⟩ := p QX QB
    obtain ⟨J,Q,JI,C2⟩ := q QB QY
    have a := RealGrid.ready (exp A)
    have b := RealGrid.ready (exp B)
    have c := RealGrid.ready (exp C0)
    exact ⟨pair H J,⟨PiecewiseMesh.supply.mpr ⟨R.1,Q.1⟩,PiecewiseMesh.close R.2 Q.2⟩,
      NamedGraph.trans (PiecewiseMesh.supply.mpr
        ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.supply c.1 b.1⟩)
        (DirectedWindowCalculus.pair_agree HI JI)
        (DirectedWindowCalculus.cocycle_names a b c),
      WeightedReal0420.join E (RealGrid.supply B)
        (WeightedReal0420.ordered (WindowRate.wide AB))
        (WeightedReal0420.ordered (WindowRate.wide BC)) C1 C2⟩

#print axioms uniformMesh
end CoefficientPole.RealExpMesh0420
