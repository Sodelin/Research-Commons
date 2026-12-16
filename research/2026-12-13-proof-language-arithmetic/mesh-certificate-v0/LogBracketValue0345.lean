import RepresentedLogEndpoint0345
import LogSeamCuts0345
import EulerRepresentedValue0345
set_option autoImplicit false
namespace CoefficientPole.LogBracketValue0345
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

def HeightBrackets (v b h : Value) (X : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ p q, lt v p ∧ le q b ∧ X.L p ∧ X.U q ∧ Near k p q ∧
    Upper (interval v p) h ∧ Lower (interval v q) h

private theorem positiveStock {s : Value} (S : lt (atom 0) s) : 0<s.v := by
  change (0:Int)*s.d<s.v*1 at S
  simpa only [Int.zero_mul,Int.mul_one] using S

/-- The actual named log integral equals a rational height if its two
    rational tests straddle the height at every precision. No selected
    bisection or continuity fact about this inverse point is assumed. -/
theorem agrees {a b v h : Value} {X : Point} (A : 0<a.v) (AB : lt a b)
    (VA : le a v) (HV : Inside a b (rat v)) (HX : Inside a b X) (W : HeightBrackets v b h X) :
    Agree (intrinsic graph HV HX) (constant h) := by
  have I := integrable A AB
  have F := LogSeamCuts0345.ready I HV HX
  have VP := ReciprocalOrder0330.pointPositive A VA
  have R (x : Value) (VX : lt v x) (XB : le x b) :
      let H := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt VX)) XB
      (Lower (interval v x) h ↔ Lower (intrinsic graph HV H) h) ∧
      (Upper (interval v x) h ↔ Upper (intrinsic graph HV H) h) := by
    dsimp only
    let H := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt VX)) XB
    have E := LogRepresentedRational0345.anchor A AB HV H VA VX XB
    exact FixedSorted.both (ReciprocalIntegrable0335.ready VP VX).1 (LogSeamCuts0345.ready I HV H).1 E h
  apply LogCofinalTarget0340.noStrict F.1 F.2
  · intro L
    obtain ⟨r,HR,LR⟩ := (MetricChart.core F.1 F.2).left h L
    obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom HR
    obtain ⟨p,q,P,QB,PL,QU,N,UP,_⟩ := W (s.d*a.d) (Int.mul_pos s.pos a.pos)
    have PB := Spike.Stack.transV (Int.le_of_lt (CutAudit.separated X.core PL QU)) QB
    let PI := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt P)) PB
    have H := RepresentedLogEndpoint0345.narrowLeft A AB PI HX PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV PI HX)
      F.1 ((R p P PB).2.mp UP) H LR T
  · intro U
    obtain ⟨r,HR,UR⟩ := (MetricChart.core F.1 F.2).right h U
    obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom HR
    obtain ⟨p,q,P,QB,PL,QU,N,_,LQ⟩ := W (s.d*a.d) (Int.mul_pos s.pos a.pos)
    have Q := TubePatch.smaller P (Int.le_of_lt (CutAudit.separated X.core PL QU))
    let QI := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt Q)) QB
    have H := RepresentedLogEndpoint0345.narrowRight A AB HX QI PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV HX QI)
      (LogSeamCuts0345.ready I HV QI).1 UR H ((R q Q QB).1.mp LQ) T

theorem unique {a b v h : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (VA : le a v) (HV : Inside a b (rat v)) (HX : Inside a b X) (HY : Inside a b Y)
    (W : HeightBrackets v b h X) (H : Agree (intrinsic graph HV HY) (constant h)) : CutHost.Same X Y := by
  have C := agrees A AB VA HV HX W
  exact EulerRepresentedValue0345.logInjective A AB HV HX HY
    (NamedGraph.trans (Q:=constant h) (fun n => ⟨h,n,Nat.le_refl _,rfl⟩) C ⟨H.2,H.1⟩)

/-- Once the cut's logical tests have been identified, narrow mixed
    brackets come from locatedness itself, not from an extra oracle. -/
theorem fromCuts {v b h l r : Value} {X : Point}
    (LV : lt v l) (RB : le r b) (L : X.L l) (U : X.U r)
    (BL : ∀ x, lt v x → X.L x → Upper (interval v x) h)
    (BU : ∀ x, lt v x → X.U x → Lower (interval v x) h) :
    HeightBrackets v b h X := by
  intro k K
  obtain ⟨x,y,HX,HY,N⟩ := CutMesh.narrow X.core L U K
  have PL : ∃ p, le l p ∧ X.L p ∧ le x p := by
    by_cases H : le l x
    · exact ⟨x,H,HX,Int.le_refl _⟩
    · exact ⟨l,Int.le_refl _,L,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  have QU : ∃ q, X.U q ∧ le q r ∧ le q y := by
    by_cases H : le y r
    · exact ⟨y,HY,H,Int.le_refl _⟩
    · exact ⟨r,U,Int.le_refl _,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  obtain ⟨p,P,PX,XP⟩ := PL
  obtain ⟨q,QX,Q,QY⟩ := QU
  have PQ := CutAudit.separated X.core PX QX
  have VP := TubePatch.smaller LV P
  have VQ := TubePatch.smaller VP (Int.le_of_lt PQ)
  refine ⟨p,q,VP,Spike.Stack.transV Q RB,PX,QX,⟨?_,?_⟩,BL p VP PX,BU q VQ QX⟩
  · exact fun H => N (CutMesh.left K XP (CutMesh.right K QY H))
  · exact fun H => Int.not_le_of_gt (RelationalTail.pos K H) (Int.le_of_lt PQ)

#print axioms fromCuts
#print axioms agrees
#print axioms unique
end CoefficientPole.LogBracketValue0345
