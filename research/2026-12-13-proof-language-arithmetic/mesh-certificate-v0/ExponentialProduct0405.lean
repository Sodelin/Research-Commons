import CompletedLogProduct0405
set_option autoImplicit false
namespace CoefficientPole.ExponentialProduct0405
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open IntrinsicWindowTransport (inside_grow)
open ReciprocalIntegrable0335 (graph integrable)
open LogSeamCuts0345 (ready)
open SignedOrderCore (weak refl)
open PiecewiseMesh (pair)

def sums (T S : Point) := pair (CutHost.name T) (CutHost.name S)

theorem sumReady (T S : Point) : CalibrationCharacterization.Ready (sums T S) := by
  have P := CutHost.name_exact T
  have Q := CutHost.name_exact S
  exact ⟨PiecewiseMesh.supply.mpr ⟨P.1,Q.1⟩,PiecewiseMesh.close P.2.1 Q.2.1⟩

def addPoint (T S : Point) : Point :=
  CutHost.value (CutShape.cut (sumReady T S).1 (sumReady T S).2)

theorem sumRead (T S : Point) : Agree (sums T S) (CutHost.name (addPoint T S)) := by
  have U := sumReady T S
  have V := CutHost.name_exact (addPoint T S)
  exact (RelationalTail.same_iff U.1 V.1 U.2 V.2.1).mpr (fun p => (V.2.2 p).1.symm)

/-- The anchored logarithm is unchanged by chart choice when both
    charts contain the same origin and endpoint. -/
theorem chartAgree {a b c d : Value} {O X : Point}
    (A : 0<a.v) (AB : lt a b) (C : 0<c.v) (CD : lt c d)
    (O1 : Inside a b O) (O2 : Inside c d O) (X1 : Inside a b X) (X2 : Inside c d X) :
    Agree (intrinsic graph O1 X1) (intrinsic graph O2 X2) := by
  have L : ∃ l : Value, 0<l.v ∧ le l a ∧ le l c := by
    by_cases E : le a c
    · exact ⟨a,A,refl _,E⟩
    · exact ⟨c,C,weak (Int.lt_of_not_ge E),refl _⟩
  have U : ∃ u : Value, le b u ∧ le d u := by
    by_cases E : le b d
    · exact ⟨d,E,refl _⟩
    · exact ⟨b,refl _,weak (Int.lt_of_not_ge E)⟩
  obtain ⟨l,LP,LA,LC⟩ := L
  obtain ⟨u,BU,DU⟩ := U
  have LU := TubePatch.smaller (TubePatch.larger LA AB) BU
  have H := integrable LP LU
  have E := IntrinsicWindowTransport.grow LA BU (fun _ _ _ _ z=>z) (integrable A AB) H O1 X1
  have F := IntrinsicWindowTransport.grow LC DU (fun _ _ _ _ z=>z) (integrable C CD) H O2 X2
  exact NamedGraph.trans (ready H (inside_grow LA BU O1) (inside_grow LA BU X1)).1 E ⟨F.2,F.1⟩

theorem rateOn {T X : Point} {a b : Value} (A : 0<a.v) (AB : lt a b)
    (O : Inside a b (rat (atom 1))) (Y : Inside a b X)
    (H : CompletedDeductiveExp0400.HasHeight T X) :
    Agree (intrinsic graph O Y) (CutHost.name T) := by
  obtain ⟨c,d,C,CD,P,Q,E⟩ := H
  exact NamedGraph.trans (ready (integrable C CD) P Q).1 (chartAgree A AB C CD O P Y Q) E

/-- The completed exponential takes addition to multiplication using
    the actual completed sum and independent real factor samples. -/
theorem law (T S : Point) :
    CutHost.Same (CompletedDeductiveExp0400.exp (addPoint T S))
      (ProductPoint0405.point (CompletedDeductiveExp0400.exp T) (CompletedDeductiveExp0400.exp S)) := by
  let X := CompletedDeductiveExp0400.exp T
  let Y := CompletedDeductiveExp0400.exp S
  obtain ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,ZL,ZU,P⟩ := CompletedLogProduct0405.commonChart
    (CompletedExpCut0400.positive T) (CompletedExpCut0400.positive S)
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HX := ProductChart0405.insideFromCuts XL XU
  let HY := ProductChart0405.insideFromCuts YL YU
  let HZ := ProductChart0405.insideFromCuts ZL ZU
  have F := rateOn A AB O HX (CompletedDeductiveExp0400.every T)
  have G := rateOn A AB O HY (CompletedDeductiveExp0400.every S)
  have R := DirectedWindowCalculus.pair_agree F G
  have I := integrable A AB
  have S0 := PiecewiseMesh.supply.mpr ⟨(ready I O HX).1,(ready I O HY).1⟩
  have E := NamedGraph.trans S0 ⟨P.2,P.1⟩ R
  have H := NamedGraph.trans (sumReady T S).1 E (sumRead T S)
  exact CompletedDeductiveExp0400.unique (CompletedDeductiveExp0400.every (addPoint T S))
    ⟨a,b,A,AB,O,HZ,H⟩

#print axioms chartAgree
#print axioms law
end CoefficientPole.ExponentialProduct0405
