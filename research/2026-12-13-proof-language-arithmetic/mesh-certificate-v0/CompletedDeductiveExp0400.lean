import CompletedExpBridge0400
import CompletedExpCut0400
import LogChartIndependence0350
set_option autoImplicit false
namespace CoefficientPole.CompletedDeductiveExp0400
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open SignedOrderCore (weak refl)

abbrev exp := CompletedExpCut0400.exp

def HasHeight (T X : Point) : Prop :=
  ∃ a b : Value, 0<a.v ∧ lt a b ∧ ∃ (O : Inside a b (rat (atom 1))) (Y : Inside a b X),
    Agree (intrinsic graph O Y) (CutHost.name T)

theorem every (T : Point) : HasHeight T (exp T) := by
  obtain ⟨a,b,A,A1,B1,L,U⟩ := CompletedExpCut0400.chart T
  have AB := TubePatch.smaller A1 (weak B1)
  let O := ChartFreeDirectedFTC.inside_rat (weak A1) (weak B1)
  have P : CompletedExpBridge0400.Tests a b A T (exp T) :=
    ⟨L,U,fun _ W H => (CompletedExpCut0400.lowerTest (ReciprocalOrder0330.pointPositive A W.1)).mp H,
      fun _ W H => (CompletedExpCut0400.upperTest (ReciprocalOrder0330.pointPositive A W.1)).mp H⟩
  exact ⟨a,b,A,AB,O,CompletedExpBridge0400.sourceInside P,CompletedExpBridge0400.readout AB (weak A1) (weak B1) O P⟩

/-- Any two independently witnessed represented solutions are equal,
    including when their comparison charts are different. -/
theorem unique {T X Y : Point} (F : HasHeight T X) (G : HasHeight T Y) : CutHost.Same X Y := by
  obtain ⟨a,b,A,AB,O,HX,FX⟩ := F
  obtain ⟨c,d,C,CD,P,HY,GY⟩ := G
  have L : ∃ l : Value, 0<l.v ∧ le l a ∧ le l c := by
    by_cases Q : le a c
    · exact ⟨a,A,refl _,Q⟩
    · exact ⟨c,C,weak (Int.lt_of_not_ge Q),refl _⟩
  have U : ∃ u : Value, le b u ∧ le d u := by
    by_cases Q : le b d
    · exact ⟨d,Q,refl _⟩
    · exact ⟨b,refl _,weak (Int.lt_of_not_ge Q)⟩
  obtain ⟨l,LP,LA,LC⟩ := L
  obtain ⟨u,BU,DU⟩ := U
  have LU := TubePatch.smaller (TubePatch.larger LA AB) BU
  have LX := IntrinsicWindowTransport.grow LA BU (fun _ _ _ _ z=>z)
    (ReciprocalIntegrable0335.integrable A AB) (ReciprocalIntegrable0335.integrable LP LU) O HX
  have LY := IntrinsicWindowTransport.grow LC DU (fun _ _ _ _ z=>z)
    (ReciprocalIntegrable0335.integrable C CD) (ReciprocalIntegrable0335.integrable LP LU) P HY
  have RS := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable A AB) O HX
  have TS := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable C CD) P HY
  have ES := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable LP LU)
    (IntrinsicWindowTransport.inside_grow LC DU P) (IntrinsicWindowTransport.inside_grow LC DU HY)
  have F0 := NamedGraph.trans RS.1 ⟨LX.2,LX.1⟩ FX
  have G0 := NamedGraph.trans TS.1 ⟨LY.2,LY.1⟩ GY
  exact EulerRepresentedValue0345.logInjective LP LU
    (IntrinsicWindowTransport.inside_grow LA BU O) (IntrinsicWindowTransport.inside_grow LA BU HX)
    (IntrinsicWindowTransport.inside_grow LC DU HY)
    (NamedGraph.trans (CutHost.name_exact T).1 F0 ⟨G0.2,G0.1⟩)

def logOn {a b : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (O : Inside a b (rat (atom 1))) (Y : Inside a b X) : Point :=
  let R := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable A AB) O Y
  CutHost.value (CutShape.cut R.1 R.2)

theorem leftInverse {a b : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (O : Inside a b (rat (atom 1))) (Y : Inside a b X) :
    CutHost.Same (exp (logOn A AB O Y)) X := by
  let T := logOn A AB O Y
  let F := intrinsic graph O Y
  have RF := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable A AB) O Y
  have RT := CutHost.name_exact T
  have E : Agree F (CutHost.name T) :=
    (RelationalTail.same_iff RF.1 RT.1 RF.2 RT.2.1).mpr (fun p => (RT.2.2 p).1.symm)
  exact unique (every T) ⟨a,b,A,AB,O,Y,E⟩

theorem rightInverse {a b : Value} {T : Point} (A : 0<a.v) (AB : lt a b)
    (O : Inside a b (rat (atom 1))) (Y : Inside a b (exp T))
    (E : Agree (intrinsic graph O Y) (CutHost.name T)) :
    CutHost.Same (logOn A AB O Y) T := by
  let F := intrinsic graph O Y
  have RF := LogSeamCuts0345.ready (ReciprocalIntegrable0335.integrable A AB) O Y
  have RT := CutHost.name_exact T
  intro p
  have S := FixedSorted.both RF.1 RT.1 E p
  exact ⟨S.1.trans (RT.2.2 p).1,S.2.trans (RT.2.2 p).2⟩

theorem ontoPositive {X : Point} (P : CutHost.less (rat (atom 0)) X) :
    ∃ T : Point, CutHost.Same (exp T) X := by
  obtain ⟨p,PP,PL⟩ := P
  obtain ⟨q,QU⟩ := X.right
  have AP : 0<p.v := by
    change 0*p.d < p.v*1 at PP
    simpa only [Int.zero_mul,Int.mul_one] using PP
  have PQ := CutAudit.separated X.core PL QU
  have L : ∃ a : Value, 0<a.v ∧ le a p ∧ le a (atom 1) := by
    by_cases E : le p (atom 1)
    · exact ⟨p,AP,refl _,E⟩
    · exact ⟨atom 1,by decide,weak (Int.lt_of_not_ge E),refl _⟩
  have U : ∃ b : Value, le q b ∧ le (atom 1) b := by
    by_cases E : le q (atom 1)
    · exact ⟨atom 1,E,refl _⟩
    · exact ⟨q,refl _,weak (Int.lt_of_not_ge E)⟩
  obtain ⟨a,A,AP0,A1⟩ := L
  obtain ⟨b,QB,B1⟩ := U
  have AB := TubePatch.smaller (TubePatch.larger AP0 PQ) QB
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  have Y : Inside a b X :=
    ⟨fun _ K => CutAudit.down X.core (weak (TubePatch.smaller K AP0)) PL,
      fun _ K => CutAudit.up X.core (weak (TubePatch.larger QB K)) QU⟩
  exact ⟨logOn A AB O Y,leftInverse A AB O Y⟩

#print axioms ontoPositive
#print axioms leftInverse
#print axioms rightInverse
#print axioms every
#print axioms unique
end CoefficientPole.CompletedDeductiveExp0400
