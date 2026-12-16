import GenericUniformFTC0430
set_option autoImplicit false
namespace CoefficientPole.RelationalPrimitive0430
open ModulusZone (Value)
open CutHost (Point less)
open RealGrid (guess Tagged)
open MetricChart (Close)
open RelationalTail (Family)
open NamedGraph (Agree)
open RealTagTree0420 (Graph Tree)
open ExpUniform0420 (HeightWindow)
open WeightedReal0420 (Cell)
open PiecewiseMesh (pair)
open PrimitiveIncrement (difference)

def read (U V : Point) : Family := difference (guess V) (guess U)

def Supported (R : Graph) (l u : Value) : Prop :=
  ∀ T, HeightWindow l u T → ∃ V, R T V

/-- Neither a selected primitive function nor single-valuedness is
    required as input: every admitted independent pair is tested. -/
def UniformRelation (G R : Graph) (l u : Value) : Prop :=
  ∀ e : Int, 0<e → ∃ m : Int, 0<m ∧ ∀ T A B V U W : Point,
    HeightWindow l u T → HeightWindow l u A → HeightWindow l u B →
    less A B → G T V → R A U → R B W →
    Close m (guess T) (guess A) → Close m (guess T) (guess B) →
    Close e (guess V) (SignedQuotient.rate (guess A) (guess U) (guess B) (guess W))

private theorem middle {l u : Value} {A B C : Point} (QA : HeightWindow l u A)
    (QC : HeightWindow l u C) (AB : less A B) (BC : less B C) : HeightWindow l u B :=
  ⟨fun P => QA.1 (CutHost.trans AB P),fun P => QC.2 (CutHost.trans P BC)⟩

private theorem tagBound {l u : Value} {A T B : Point} (QA : HeightWindow l u A)
    (QB : HeightWindow l u B) (H : Tagged A T B) : HeightWindow l u T := by
  have TA : ¬less T A := fun ⟨p,U,L⟩ => T.core.apart p (H.1 p L) U
  have BT : ¬less B T := fun ⟨p,U,L⟩ => T.core.apart p L (H.2 p U)
  exact ⟨fun P => (CutHost.cotrans P A).elim TA QA.1,
    fun P => (CutHost.cotrans P B).elim QB.2 BT⟩

theorem widthEstimate {G R : Graph} {l u : Value}
    (D : UniformRelation G R l u) (RS : Supported R l u) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ X Y S,
      HeightWindow l u X → HeightWindow l u Y → Tree G m X Y S →
      ∀ U V, R X U → R Y V →
      ∃ H : Family, RateGate.Ready H ∧ Agree H (read U V) ∧
        Cell E (guess X) (guess Y) H S := by
  obtain ⟨m,M,Q⟩ := D e E
  refine ⟨m,M,fun X Y S QX QY h => ?_⟩
  induction h with
  | @leaf A B T V AB F T0 G0 =>
    intro U W AU BW
    have a := RealGrid.ready U
    have b := RealGrid.ready W
    let K : RateGate.Ready (read U W) :=
      ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.below b.2 a.2⟩
    have N := RealFineClose0420.ends M AB F T0
    exact ⟨_,K,⟨K.2,K.2⟩,WeightedReal0420.ofRate E a.1 b.1 (RealGrid.supply V)
      (WindowRate.wide AB)
      (NamedContinuity.reverse (Q T A B V U W (tagBound QX QY T0) QX QY AB G0 AU BW N.1 N.2))⟩
  | @join A B C S U t v p q =>
    intro F K AF CK
    have AB := RealTagTree0420.ordered t
    have BC := RealTagTree0420.ordered v
    have QB := middle QX QY AB BC
    obtain ⟨M0,BM⟩ := RS B QB
    obtain ⟨H,FH,HI,C1⟩ := p QX QB F M0 AF BM
    obtain ⟨J,QJ,JI,C2⟩ := q QB QY M0 K BM CK
    have a := RealGrid.ready F
    have b := RealGrid.ready M0
    have c := RealGrid.ready K
    exact ⟨pair H J,⟨PiecewiseMesh.supply.mpr ⟨FH.1,QJ.1⟩,PiecewiseMesh.close FH.2 QJ.2⟩,
      NamedGraph.trans (PiecewiseMesh.supply.mpr
        ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.supply c.1 b.1⟩)
        (DirectedWindowCalculus.pair_agree HI JI)
        (DirectedWindowCalculus.cocycle_names a b c),
      WeightedReal0420.join E (RealGrid.supply B)
        (WeightedReal0420.ordered (WindowRate.wide AB))
        (WeightedReal0420.ordered (WindowRate.wide BC)) C1 C2⟩

theorem uniform {G R : Graph} {l u : Value}
    (D : UniformRelation G R l u) (RS : Supported R l u) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ (X Y : Point) (S : Family),
      HeightWindow l u X → HeightWindow l u Y → Tree G m X Y S →
      ∀ U V, R X U → R Y V → Close j S (read U V) := by
  obtain ⟨B,B0,W⟩ := WeightedReal0420.namedBox l u
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  let e := (2*(2*(2*j)))*(B+B)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.mul_nonneg (by decide)
      (Int.mul_nonneg (by decide) (Int.le_of_lt J2)))
      (Int.add_nonneg (Int.le_of_lt B0) (Int.le_of_lt B0))) (by decide)
  obtain ⟨m,M,Q⟩ := widthEstimate D RS E
  refine ⟨m,M,fun X Y S HX HY T U V XU YV => ?_⟩
  obtain ⟨H,RH,HI,C⟩ := Q X Y S HX HY T U V XU YV
  have K := WeightedReal0420.closeCell E J2 C (RealGrid.supply X) (RealGrid.supply Y)
    (WeightedReal0420.ordered (WindowRate.wide (RealTagTree0420.ordered T)))
    (W X Y (RealExpConvergence0425.inside HX) (RealExpConvergence0425.inside HY))
    RH.2 (RealTagTree0420.complete T).2 (Int.le_refl e)
  exact NamedContinuity.join RH.1 (NamedContinuity.reverse K) (NamedContinuity.close_of_agree HI J2)

theorem ready {G R : Graph} {l u : Value} {X Y U V : Point}
    (D : UniformRelation G R l u) (RS : Supported R l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) (XY : less X Y)
    (G0 : GenericUniformFTC0430.RationalSupport G X Y) (XU : R X U) (YV : R Y V) :
    RateGate.Ready (CompletedMeshIntegral0425.readings G X Y) ∧
      Agree (CompletedMeshIntegral0425.readings G X Y) (read U V) := by
  have X0 := RealGrid.ready U
  have Y0 := RealGrid.ready V
  have E := CompletedMeshIntegral0425.agrees
    (PrimitiveIncrement.supply Y0.1 X0.1) (PrimitiveIncrement.below Y0.2 X0.2)
    (G:=G) (X:=X) (Y:=Y) (fun j J => by
      obtain ⟨m,M,H⟩ := uniform D RS J
      exact ⟨m,M,fun S T => H X Y S HX HY T U V XU YV⟩)
  exact ⟨⟨CompletedMeshIntegral0425.supply XY G0,E.2⟩,E.1⟩

#print axioms widthEstimate
#print axioms ready
end CoefficientPole.RelationalPrimitive0430
