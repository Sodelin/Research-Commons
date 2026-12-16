import CompletedMeshIntegral0425
set_option autoImplicit false

namespace CoefficientPole.GenericUniformFTC0430
open ModulusZone (Value)
open CutHost (Point less rat name sub)
open RealGrid (guess Tagged)
open MetricChart (Close)
open RelationalTail (Family)
open NamedGraph (Agree)
open RealTagTree0420 (Graph Tree)
open ExpUniform0420 (HeightWindow)
open RealMeshReverse0420 (increment)
open WeightedReal0420 (Cell)
open PiecewiseMesh (pair)
open CompletedMeshIntegral0425 (readings)

abbrev secant (P : Point → Point) (A B : Point) : Family :=
  SignedQuotient.rate (guess A) (guess (P A)) (guess B) (guess (P B))

/-- Only ascending strict secants are needed. No global continuity,
    point-valued derivative function, or primitive evaluator at
    rational test positions is separately required. -/
def UniformDerivative (G : Graph) (P : Point → Point) (l u : Value) : Prop :=
  ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ T A B V : Point,
    HeightWindow l u T → HeightWindow l u A → HeightWindow l u B →
    less A B → G T V →
    Close m (guess T) (guess A) → Close m (guess T) (guess B) →
    Close e (guess V) (secant P A B)

def RationalSupport (G : Graph) (X Y : Point) : Prop :=
  ∀ t : Value, less X (rat t) → less (rat t) Y → ∃ V, G (rat t) V

private theorem middle {l u : Value} {A B C : Point} (QA : HeightWindow l u A)
    (QC : HeightWindow l u C) (AB : less A B) (BC : less B C) : HeightWindow l u B :=
  ⟨fun P => QA.1 (CutHost.trans AB P),fun P => QC.2 (CutHost.trans P BC)⟩

private theorem tagBound {l u : Value} {A T B : Point} (QA : HeightWindow l u A)
    (QB : HeightWindow l u B) (H : Tagged A T B) : HeightWindow l u T := by
  have TA : ¬less T A := fun ⟨p,U,L⟩ => T.core.apart p (H.1 p L) U
  have BT : ¬less B T := fun ⟨p,U,L⟩ => T.core.apart p L (H.2 p U)
  exact ⟨fun P => (CutHost.cotrans P A).elim TA QA.1,
    fun P => (CutHost.cotrans P B).elim QB.2 BT⟩

theorem widthEstimate {G : Graph} {P : Point → Point} {l u : Value}
    (D : UniformDerivative G P l u) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ X Y S,
      HeightWindow l u X → HeightWindow l u Y → Tree G m X Y S →
      ∃ H : Family, RateGate.Ready H ∧ Agree H (increment P X Y) ∧
        Cell E (guess X) (guess Y) H S := by
  obtain ⟨m,M,U⟩ := D e E
  refine ⟨m,M,fun X Y S QX QY h => ?_⟩
  induction h with
  | @leaf A B T V AB F T0 G0 =>
    have a := RealGrid.ready (P A)
    have b := RealGrid.ready (P B)
    let R : RateGate.Ready (increment P A B) :=
      ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.below b.2 a.2⟩
    have N := RealFineClose0420.ends M AB F T0
    exact ⟨_,R,⟨R.2,R.2⟩,WeightedReal0420.ofRate E a.1 b.1 (RealGrid.supply V)
      (WindowRate.wide AB)
      (NamedContinuity.reverse (U T A B V (tagBound QX QY T0) QX QY AB G0 N.1 N.2))⟩
  | @join A B C S U t v p q =>
    have AB := RealTagTree0420.ordered t
    have BC := RealTagTree0420.ordered v
    have QB := middle QX QY AB BC
    obtain ⟨H,R,HI,C1⟩ := p QX QB
    obtain ⟨J,Q,JI,C2⟩ := q QB QY
    have a := RealGrid.ready (P A)
    have b := RealGrid.ready (P B)
    have c := RealGrid.ready (P C)
    exact ⟨pair H J,⟨PiecewiseMesh.supply.mpr ⟨R.1,Q.1⟩,PiecewiseMesh.close R.2 Q.2⟩,
      NamedGraph.trans (PiecewiseMesh.supply.mpr
        ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.supply c.1 b.1⟩)
        (DirectedWindowCalculus.pair_agree HI JI) (DirectedWindowCalculus.cocycle_names a b c),
      WeightedReal0420.join E (RealGrid.supply B)
        (WeightedReal0420.ordered (WindowRate.wide AB))
        (WeightedReal0420.ordered (WindowRate.wide BC)) C1 C2⟩

theorem uniform {G : Graph} {P : Point → Point} {l u : Value}
    (D : UniformDerivative G P l u) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ (X Y : Point) (S : Family),
      HeightWindow l u X → HeightWindow l u Y → Tree G m X Y S →
      Close j S (increment P X Y) := by
  obtain ⟨B,B0,W⟩ := WeightedReal0420.namedBox l u
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  let e := (2*(2*(2*j)))*(B+B)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.mul_nonneg (by decide)
      (Int.mul_nonneg (by decide) (Int.le_of_lt J2)))
      (Int.add_nonneg (Int.le_of_lt B0) (Int.le_of_lt B0))) (by decide)
  obtain ⟨m,M,A⟩ := widthEstimate D E
  refine ⟨m,M,fun X Y S HX HY T => ?_⟩
  obtain ⟨H,R,HI,C⟩ := A X Y S HX HY T
  have K := WeightedReal0420.closeCell E J2 C (RealGrid.supply X) (RealGrid.supply Y)
    (WeightedReal0420.ordered (WindowRate.wide (RealTagTree0420.ordered T)))
    (W X Y (RealExpConvergence0425.inside HX) (RealExpConvergence0425.inside HY))
    R.2 (RealTagTree0420.complete T).2 (Int.le_refl e)
  exact NamedContinuity.join R.1 (NamedContinuity.reverse K) (NamedContinuity.close_of_agree HI J2)

theorem ready {G : Graph} {P : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative G P l u) (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (XY : less X Y) (G0 : RationalSupport G X Y) :
    RateGate.Ready (readings G X Y) ∧ Agree (readings G X Y) (increment P X Y) := by
  have RX := RealGrid.ready (P X)
  have RY := RealGrid.ready (P Y)
  have E := CompletedMeshIntegral0425.agrees
    (PrimitiveIncrement.supply RY.1 RX.1) (PrimitiveIncrement.below RY.2 RX.2)
    (G:=G) (X:=X) (Y:=Y) (fun k K => by
      obtain ⟨m,M,H⟩ := uniform D K
      exact ⟨m,M,fun S T => H X Y S HX HY T⟩)
  exact ⟨⟨CompletedMeshIntegral0425.supply XY G0,E.2⟩,E.1⟩

/-- The value of the integral is constructed from the tagged tree
    aggregate; its definition does not replace it by P(Y)-P(X). -/
def integral {G : Graph} {P : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative G P l u) (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (XY : less X Y) (G0 : RationalSupport G X Y) : Point :=
  let R := (ready D HX HY XY G0).1
  CutHost.value (CutShape.cut R.1 R.2)

theorem actual {G : Graph} {P : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative G P l u) (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (XY : less X Y) (G0 : RationalSupport G X Y) :
    CutHost.Same (integral D HX HY XY G0) (sub (P Y) (P X)) := by
  have RX := CutHost.name_exact (P X)
  have RY := CutHost.name_exact (P Y)
  have GX := RealGrid.ready (P X)
  have GY := RealGrid.ready (P Y)
  have XG := CompletedExpContinuity0415.nameGuess (P X)
  have YG := CompletedExpContinuity0415.nameGuess (P Y)
  have M := PrimitiveIncrement.congr
    (show Agree (guess (P Y)) (name (P Y)) from ⟨YG.2,YG.1⟩)
    (show Agree (guess (P X)) (name (P X)) from ⟨XG.2,XG.1⟩)
  have S := CutHost.agree (PrimitiveIncrement.supply RY.1 RX.1)
    (CutHost.sub_rep RY.1 RX.1 RY.2.2 RX.2.2)
  have E := NamedGraph.trans (PrimitiveIncrement.supply RY.1 RX.1) M S
  have W := NamedGraph.trans (PrimitiveIncrement.supply GY.1 GX.1) (ready D HX HY XY G0).2 E
  have A := CutHost.name_exact (integral D HX HY XY G0)
  have B := CutHost.name_exact (sub (P Y) (P X))
  have R := (ready D HX HY XY G0).1
  have N := (RelationalTail.same_iff A.1 R.1 A.2.1 R.2).mpr (fun p => (A.2.2 p).1)
  have C := NamedGraph.trans R.1 N W
  intro p
  have V := FixedSorted.both A.1 B.1 C p
  exact ⟨((A.2.2 p).1.symm.trans V.1).trans (B.2.2 p).1,
    ((A.2.2 p).2.symm.trans V.2).trans (B.2.2 p).2⟩

#print axioms widthEstimate
#print axioms uniform
#print axioms ready
#print axioms actual
end CoefficientPole.GenericUniformFTC0430
