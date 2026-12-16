import RepresentedLogEndpoint0345
import LogSeamCuts0345
import EulerRepresentedValue0345
import LogReciprocity0350
set_option autoImplicit false
namespace CoefficientPole.LogLeftBracketValue0350
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (atom Near)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open NamedGraph (Agree constant)
open RelationalTail (Lower Upper)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic)
open LogPositivity0335 (interval)
open LogReciprocity0350 (log)
open OrientedCut (reverse)

def HeightBrackets (a h : Value) (X : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ p q, le a p ∧ lt q (atom 1) ∧ X.L p ∧ X.U q ∧ Near k p q ∧
    Upper (log p) h ∧ Lower (log q) h

private theorem mirror {F D : RelationalTail.Family} (E : Agree F D) : Agree (reverse F) (reverse D) := by
  have step {X Y : RelationalTail.Family} (H : RelationalTail.Below X Y) :
      RelationalTail.Below (reverse Y) (reverse X) := by
    intro k K
    obtain ⟨n,N⟩ := H k K
    refine ⟨n,?_⟩
    intro x y X0 Y0 S
    obtain ⟨u,U,rfl⟩ := OrientedCut.late.mp X0
    obtain ⟨v,V,rfl⟩ := OrientedCut.late.mp Y0
    exact N v u V U (OrientedCut.reflected.mp S)
  exact ⟨step E.2,step E.1⟩

theorem rationalBelowOne {a b x : Value} (A : 0<a.v) (AB : lt a b)
    (AX : le a x) (X : lt x (atom 1)) (B : le (atom 1) b)
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b (rat x)) :
    Agree (log x) (intrinsic graph HO HX) := by
  rw [LogReciprocity0350.below X]
  have I := integrable A AB
  have E := LogRepresentedRational0345.anchor A AB HX HO AX X B
  have R := IntrinsicDirectedAnchor.intrinsic_reflection I HX HO
  exact NamedGraph.trans (OrientedCut.supply (LogSeamCuts0345.ready I HX HO).1)
    (mirror E) ⟨R.2,R.1⟩

private theorem positiveStock {s : Value} (S : lt (atom 0) s) : 0<s.v := by
  change (0:Int)*s.d<s.v*1 at S
  simpa only [Int.zero_mul,Int.mul_one] using S

/-- The actual named log integral equals a rational height if its two
    rational tests straddle the height at every precision. No selected
    bisection or continuity fact about this inverse point is assumed. -/
theorem agrees {a b h : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (B : le (atom 1) b) (HV : Inside a b (rat (atom 1))) (HX : Inside a b X)
    (W : HeightBrackets a h X) : Agree (intrinsic graph HV HX) (constant h) := by
  have I := integrable A AB
  have F := LogSeamCuts0345.ready I HV HX
  have R (x : Value) (AX : le a x) (VX : lt x (atom 1)) :
      let H := ChartFreeDirectedFTC.inside_rat AX (FamilyFTC.trans (Int.le_of_lt VX) B)
      (Lower (log x) h ↔ Lower (intrinsic graph HV H) h) ∧
      (Upper (log x) h ↔ Upper (intrinsic graph HV H) h) := by
    dsimp only
    let H := ChartFreeDirectedFTC.inside_rat AX (FamilyFTC.trans (Int.le_of_lt VX) B)
    have E := rationalBelowOne A AB AX VX B HV H
    exact FixedSorted.both (LogReciprocity0350.ready (ReciprocalOrder0330.pointPositive A AX)).1
      (LogSeamCuts0345.ready I HV H).1 E h
  apply LogCofinalTarget0340.noStrict F.1 F.2
  · intro L
    obtain ⟨r,HR,LR⟩ := (MetricChart.core F.1 F.2).left h L
    obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom HR
    obtain ⟨p,q,AP,Q,PL,QU,N,UP,_⟩ := W (s.d*a.d) (Int.mul_pos s.pos a.pos)
    have P := TubePatch.larger (Int.le_of_lt (CutAudit.separated X.core PL QU)) Q
    let PI := ChartFreeDirectedFTC.inside_rat AP (FamilyFTC.trans (Int.le_of_lt P) B)
    have H := RepresentedLogEndpoint0345.narrowLeft A AB PI HX PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV PI HX)
      F.1 ((R p AP P).2.mp UP) H LR T
  · intro U
    obtain ⟨r,HR,UR⟩ := (MetricChart.core F.1 F.2).right h U
    obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom HR
    obtain ⟨p,q,AP,Q,PL,QU,N,_,LQ⟩ := W (s.d*a.d) (Int.mul_pos s.pos a.pos)
    have AQ := FamilyFTC.trans AP (Int.le_of_lt (CutAudit.separated X.core PL QU))
    let QI := ChartFreeDirectedFTC.inside_rat AQ (FamilyFTC.trans (Int.le_of_lt Q) B)
    have H := RepresentedLogEndpoint0345.narrowRight A AB HX QI PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV HX QI)
      (LogSeamCuts0345.ready I HV QI).1 UR H ((R q AQ Q).1.mp LQ) T


#print axioms rationalBelowOne
#print axioms agrees
end CoefficientPole.LogLeftBracketValue0350
