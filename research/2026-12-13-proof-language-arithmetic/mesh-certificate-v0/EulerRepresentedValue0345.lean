import EulerNarrowBracket0345
import RepresentedLogEndpoint0345
import LogSeamCuts0345
set_option autoImplicit false
namespace CoefficientPole.EulerRepresentedValue0345
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open NamedGraph (Agree constant)
open RelationalTail (Below Supply lower_cutoff)
open RelationalTail (Family Lower Upper)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic)
open DeductiveEuler0340 (e)
open SignedOrderCore (weak refl)
open LogSeamCuts0345 (positiveRoom narrowArea contradictory)

private abbrev a := atom 1
private abbrev b := atom 8
private theorem A : 0<a.v := by decide
private theorem AB : lt a b := by decide
private theorem I : OrdinaryFreeSeam.Integrates graph a b := integrable A AB

def origin : Inside a b (rat a) :=
  ChartFreeDirectedFTC.inside_rat (refl _) (weak AB)

def eInside : Inside a b e := by
  have P := CutHost.left.mp DeductiveEuler0340.twoThree.1
  have Q := CutHost.right.mp DeductiveEuler0340.twoThree.2
  constructor
  · exact fun p P0 => CutAudit.down e.core (weak (TubePatch.smaller P0 (by decide : le a (atom 2)))) P
  · exact fun p P0 => CutAudit.up e.core (weak (TubePatch.larger (by decide : le (atom 3) b) P0)) Q

def readout : Family := intrinsic graph origin eInside

private theorem rationalCuts {x : Value} (X : lt a x) (B : le x b) :
    let H := ChartFreeDirectedFTC.inside_rat (weak X) B
    ((Lower (LogPositivity0335.interval a x) a ↔ Lower (intrinsic graph origin H) a) ∧
     (Upper (LogPositivity0335.interval a x) a ↔ Upper (intrinsic graph origin H) a)) := by
  dsimp only
  let H := ChartFreeDirectedFTC.inside_rat (weak X) B
  have E := LogRepresentedRational0345.anchor A AB origin H (refl _) X B
  exact FixedSorted.both (ReciprocalIntegrable0335.ready A X).1 (LogSeamCuts0345.ready I origin H).1 E a

theorem notBelow : ¬ Upper readout a := by
  intro U
  have F := LogSeamCuts0345.ready I origin eInside
  obtain ⟨r,R,UR⟩ := (MetricChart.core F.1 F.2).right a U
  obtain ⟨s,S,T⟩ := positiveRoom R
  obtain ⟨p,q,P,_,PL,QU,_,QB,PQ,N,_,HQ⟩ := EulerNarrowBracket0345.logged s.pos
  have Q := TubePatch.smaller P (weak PQ)
  let QI := ChartFreeDirectedFTC.inside_rat (weak Q) QB
  have H := RepresentedLogEndpoint0345.upperRight A AB eInside QI PL QU (narrowArea S N)
  have L := (rationalCuts Q QB).1.mp HQ
  exact contradictory (LogSeamCuts0345.seam I origin eInside QI)
    (LogSeamCuts0345.ready I origin QI).1 UR H L T

theorem notAbove : ¬ Lower readout a := by
  intro L
  have F := LogSeamCuts0345.ready I origin eInside
  obtain ⟨r,R,LR⟩ := (MetricChart.core F.1 F.2).left a L
  obtain ⟨s,S,T⟩ := positiveRoom R
  obtain ⟨p,q,P,_,PL,QU,_,QB,PQ,N,HP,_⟩ := EulerNarrowBracket0345.logged s.pos
  have PB := FamilyFTC.trans (weak PQ) QB
  let PI := ChartFreeDirectedFTC.inside_rat (weak P) PB
  have H := RepresentedLogEndpoint0345.upperLeft A AB PI eInside PL QU (narrowArea S N)
  have U := (rationalCuts P PB).2.mp HP
  exact contradictory (LogSeamCuts0345.seam I origin PI eInside) F.1 U H LR T

/-- Computing the ordinary represented reciprocal integral at the
    constructed inverse cut gives exactly one. -/
theorem logE : Agree readout (constant a) :=
  let F := LogSeamCuts0345.ready I origin eInside
  LogCofinalTarget0340.noStrict F.1 F.2 notAbove notBelow

theorem logInjective {a b : Value} {O X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (E : Agree (intrinsic graph HO HX) (intrinsic graph HO HY)) : CutHost.Same X Y := by
  have FX := (LogSeamCuts0345.ready (integrable A AB) HO HX).1
  have FY := (LogSeamCuts0345.ready (integrable A AB) HO HY).1
  have impossible {F G : RelationalTail.Family}
      (SF : Supply F) (SG : Supply G) (B : Below G F) (U : AnchoredMean.Up F G) : False := by
    obtain ⟨j,J,n,N⟩ := U
    obtain ⟨m,M'⟩ := B j J
    obtain ⟨x,X⟩ := SF (max n m)
    obtain ⟨y,Y⟩ := SG (max n m)
    exact M' y x (lower_cutoff (Nat.le_max_right ..) Y) (lower_cutoff (Nat.le_max_right ..) X)
      (N x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y))
  apply CutHost.tight
  · intro L
    exact impossible FX FY E.2 (RepresentedLogBracket0340.logStrict A AB HO HX HY ⟨HX.1,L,HY.2⟩)
  · intro L
    exact impossible FY FX E.1 (RepresentedLogBracket0340.logStrict A AB HO HY HX ⟨HY.1,L,HX.2⟩)

theorem uniqueSolution {X : Point} (HX : Inside a b X)
    (H : Agree (intrinsic graph origin HX) (constant a)) : CutHost.Same X e := by
  have S : RelationalTail.Supply (constant a) := fun n => ⟨a,n,Nat.le_refl _,rfl⟩
  exact logInjective A AB origin HX eInside
    (NamedGraph.trans S H ⟨logE.2,logE.1⟩)

def eSpan : RealWindow.Span a b (rat a) e :=
  ⟨origin.1,CutHost.left.mpr (CutAudit.down e.core (by decide : le a (atom 2))
    (CutHost.left.mp DeductiveEuler0340.twoThree.1)),eInside.2⟩

theorem taggedLogE : Agree (RealWindow.readings graph a b (rat a) e) (constant a) := by
  have E := PaddedAnchorChart.directed_read (IntrinsicDirectedAnchor.anchor_left a) I origin eInside
    (DirectedWindowCalculus.Orientation.forward eSpan)
  exact NamedGraph.trans (LogSeamCuts0345.ready I origin eInside).1 ⟨E.2,E.1⟩ logE

#print axioms taggedLogE
#print axioms logE
#print axioms uniqueSolution
end CoefficientPole.EulerRepresentedValue0345
