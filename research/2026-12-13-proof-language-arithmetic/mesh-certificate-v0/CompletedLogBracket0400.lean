import LogBracketValue0345
set_option autoImplicit false
namespace CoefficientPole.CompletedLogBracket0400
open ModulusZone (Value)
open CutHost (Point rat)
open MovingWindow (Near atom)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open NamedGraph (Agree)
open RelationalTail (Family Lower Upper Below)
open CalibrationCharacterization (Ready)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic)
open LogPositivity0335 (interval)

def UpperTests (F H : Family) : Prop := ∀ t, Upper H t → Upper F t
def LowerTests (F H : Family) : Prop := ∀ t, Lower F t → Lower H t

def HeightBrackets (v b : Value) (H : Family) (X : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ p q, lt v p ∧ le q b ∧ X.L p ∧ X.U q ∧ Near k p q ∧
    UpperTests (interval v p) H ∧ LowerTests H (interval v q)

private theorem positiveStock {s : Value} (S : lt (atom 0) s) : 0<s.v := by
  change (0:Int)*s.d<s.v*1 at S
  simpa only [Int.zero_mul,Int.mul_one] using S

private theorem rationalMiddle {r s : Value} (R : lt r s) : ∃ m, lt r m ∧ lt m s := by
  obtain ⟨m,M,N⟩ := CutHost.dense (CutHost.embed.mpr R)
  exact ⟨m,CutHost.embed.mp M,CutHost.embed.mp N⟩

/-- Narrow rational brackets identified by relative tests certify an
    arbitrary ready target name, not just a rational log height. -/
theorem agrees {a b v : Value} {H : Family} {X : Point} (A : 0<a.v) (AB : lt a b)
    (VA : le a v) (HV : Inside a b (rat v)) (HX : Inside a b X)
    (RH : Ready H) (W : HeightBrackets v b H X) :
    Agree (intrinsic graph HV HX) H := by
  let F := intrinsic graph HV HX
  have I := integrable A AB
  have RF := LogSeamCuts0345.ready I HV HX
  have VP := ReciprocalOrder0330.pointPositive A VA
  have Rat (x t : Value) (VX : lt v x) (XB : le x b) :
      let C := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt VX)) XB
      (Lower (interval v x) t ↔ Lower (intrinsic graph HV C) t) ∧
      (Upper (interval v x) t ↔ Upper (intrinsic graph HV C) t) := by
    dsimp only
    let C := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt VX)) XB
    have E := LogRepresentedRational0345.anchor A AB HV C VA VX XB
    exact FixedSorted.both (ReciprocalIntegrable0335.ready VP VX).1 (LogSeamCuts0345.ready I HV C).1 E t
  apply (RelationalTail.same_iff RF.1 RH.1 RF.2 RH.2).mpr
  intro t
  constructor
  · intro LF
    obtain ⟨r,TR,LR⟩ := (MetricChart.core RF.1 RF.2).left t LF
    obtain ⟨m,TM,MR⟩ := rationalMiddle TR
    apply ((MetricChart.core RH.1 RH.2).locate t m TM).resolve_right
    intro UH
    obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom MR
    obtain ⟨p,q,P,QB,PL,QU,N,UP,_⟩ := W (s.d*a.d) (Int.mul_pos s.pos a.pos)
    have PB := Spike.Stack.transV (Int.le_of_lt (CutAudit.separated X.core PL QU)) QB
    let PI := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt P)) PB
    have J := RepresentedLogEndpoint0345.narrowLeft A AB PI HX PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV PI HX)
      RF.1 ((Rat p m P PB).2.mp (UP m UH)) J LR T
  · intro LH
    obtain ⟨r,TR,LR⟩ := (MetricChart.core RH.1 RH.2).left t LH
    obtain ⟨m,TM,MR⟩ := rationalMiddle TR
    apply ((MetricChart.core RF.1 RF.2).locate t m TM).resolve_right
    intro UF
    obtain ⟨s,S,T⟩ := LogSeamCuts0345.positiveRoom MR
    obtain ⟨p,q,P,QB,PL,QU,N,_,LQ⟩ := W (s.d*a.d) (Int.mul_pos s.pos a.pos)
    have Q := TubePatch.smaller P (Int.le_of_lt (CutAudit.separated X.core PL QU))
    let QI := ChartFreeDirectedFTC.inside_rat (Spike.Stack.transV VA (Int.le_of_lt Q)) QB
    have J := RepresentedLogEndpoint0345.narrowRight A AB HX QI PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV HX QI)
      (LogSeamCuts0345.ready I HV QI).1 UF J ((Rat q r Q QB).1.mp (LQ r LR)) T

theorem unique {a b v : Value} {H : Family} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (VA : le a v) (HV : Inside a b (rat v)) (HX : Inside a b X) (HY : Inside a b Y)
    (RH : Ready H) (W : HeightBrackets v b H X) (E : Agree (intrinsic graph HV HY) H) : CutHost.Same X Y :=
  EulerRepresentedValue0345.logInjective A AB HV HX HY
    (NamedGraph.trans RH.1 (agrees A AB VA HV HX RH W) ⟨E.2,E.1⟩)

theorem fromCuts {v b l r : Value} {H : Family} {X : Point}
    (LV : lt v l) (RB : le r b) (L : X.L l) (U : X.U r)
    (BL : ∀ x, lt v x → X.L x → UpperTests (interval v x) H)
    (BU : ∀ x, lt v x → X.U x → LowerTests H (interval v x)) :
    HeightBrackets v b H X := by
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
  · exact fun Z => N (CutMesh.left K XP (CutMesh.right K QY Z))
  · exact fun Z => Int.not_le_of_gt (RelationalTail.pos K Z) (Int.le_of_lt PQ)

#print axioms agrees
#print axioms unique
#print axioms fromCuts
end CoefficientPole.CompletedLogBracket0400
