import CompletedLogBracket0400
import SignedLogRepresented0350
set_option autoImplicit false
namespace CoefficientPole.CompletedSignedLogBracket0400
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
open LogReciprocity0350 (log)
open CompletedLogBracket0400 (UpperTests LowerTests)
open WindowOscillation (InWindow)

def HeightBrackets (a b : Value) (H : Family) (X : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ p q, le a p ∧ le q b ∧ X.L p ∧ X.U q ∧ Near k p q ∧
    UpperTests (log p) H ∧ LowerTests H (log q)

private theorem positiveStock {s : Value} (S : lt (atom 0) s) : 0<s.v := by
  change (0:Int)*s.d<s.v*1 at S
  simpa only [Int.zero_mul,Int.mul_one] using S

private theorem rationalMiddle {r s : Value} (R : lt r s) : ∃ m, lt r m ∧ lt m s := by
  obtain ⟨m,M,N⟩ := CutHost.dense (CutHost.embed.mpr R)
  exact ⟨m,CutHost.embed.mp M,CutHost.embed.mp N⟩

/-- Narrow rational brackets identified by relative tests certify an
    arbitrary ready target name, not just a rational log height. -/
theorem agrees {a b : Value} {H : Family} {X : Point} (A : 0<a.v) (AB : lt a b)
    (A1 : le a (atom 1)) (B1 : le (atom 1) b) (HV : Inside a b (rat (atom 1))) (HX : Inside a b X)
    (RH : Ready H) (W : HeightBrackets a b H X) :
    Agree (intrinsic graph HV HX) H := by
  let F := intrinsic graph HV HX
  have I := integrable A AB
  have RF := LogSeamCuts0345.ready I HV HX
  have Rat (x t : Value) (AX : le a x) (XB : le x b) :
      let C := ChartFreeDirectedFTC.inside_rat AX XB
      (Lower (log x) t ↔ Lower (intrinsic graph HV C) t) ∧
      (Upper (log x) t ↔ Upper (intrinsic graph HV C) t) := by
    dsimp only
    let C := ChartFreeDirectedFTC.inside_rat AX XB
    have E := SignedLogRepresented0350.agrees A AB A1 B1 AX XB HV C
    exact FixedSorted.both (LogReciprocity0350.ready (ReciprocalOrder0330.pointPositive A AX)).1
      (LogSeamCuts0345.ready I HV C).1 E t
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
    let PI := ChartFreeDirectedFTC.inside_rat P PB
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
    have Q := Spike.Stack.transV P (Int.le_of_lt (CutAudit.separated X.core PL QU))
    let QI := ChartFreeDirectedFTC.inside_rat Q QB
    have J := RepresentedLogEndpoint0345.narrowRight A AB HX QI PL QU (positiveStock S) N
    exact LogSeamCuts0345.contradictory (LogSeamCuts0345.seam I HV HX QI)
      (LogSeamCuts0345.ready I HV QI).1 UF J ((Rat q r Q QB).1.mp (LQ r LR)) T

theorem unique {a b : Value} {H : Family} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (A1 : le a (atom 1)) (B1 : le (atom 1) b) (HV : Inside a b (rat (atom 1)))
    (HX : Inside a b X) (HY : Inside a b Y) (RH : Ready H)
    (W : HeightBrackets a b H X) (E : Agree (intrinsic graph HV HY) H) : CutHost.Same X Y :=
  EulerRepresentedValue0345.logInjective A AB HV HX HY
    (NamedGraph.trans RH.1 (agrees A AB A1 B1 HV HX RH W) ⟨E.2,E.1⟩)

theorem fromCuts {a b l r : Value} {H : Family} {X : Point}
    (AL : le a l) (RB : le r b) (L : X.L l) (U : X.U r)
    (BL : ∀ x, InWindow x a b → X.L x → UpperTests (log x) H)
    (BU : ∀ x, InWindow x a b → X.U x → LowerTests H (log x)) :
    HeightBrackets a b H X := by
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
  have AP := Spike.Stack.transV AL P
  have QB := Spike.Stack.transV Q RB
  have AQ := Spike.Stack.transV AP (Int.le_of_lt PQ)
  have PB := Spike.Stack.transV (Int.le_of_lt PQ) QB
  refine ⟨p,q,AP,QB,PX,QX,⟨?_,?_⟩,BL p ⟨AP,PB⟩ PX,BU q ⟨AQ,QB⟩ QX⟩
  · exact fun Z => N (CutMesh.left K XP (CutMesh.right K QY Z))
  · exact fun Z => Int.not_le_of_gt (RelationalTail.pos K Z) (Int.le_of_lt PQ)

/-- Conversion from the existential lower/upper tests of the
    completed exponential cut. A rational intermediate height witnesses
    a genuinely strict comparison; no comparison of two names is used. -/
theorem lowerWitness {F H : Family}
    (SH : RelationalTail.Supply H) (W : ∃ h, Lower H h ∧ Upper F h) : UpperTests F H := by
  intro t T
  obtain ⟨h,HL,U⟩ := W
  obtain ⟨j,J,n,N⟩ := U
  exact ⟨j,J,n,fun x X => CutMesh.right J (Int.le_of_lt (CutShape.separated SH HL T)) (N x X)⟩

theorem upperWitness {F H : Family}
    (SH : RelationalTail.Supply H) (W : ∃ h, Upper H h ∧ Lower F h) : LowerTests H F := by
  intro t T
  obtain ⟨h,HU,L⟩ := W
  obtain ⟨j,J,n,N⟩ := L
  exact ⟨j,J,n,fun x X => CutMesh.left J (Int.le_of_lt (CutShape.separated SH T HU)) (N x X)⟩

theorem lowerPointWitness {F : Family} {T : Point}
    (W : ∃ h, T.L h ∧ Upper F h) : UpperTests F (RealGrid.guess T) := by
  obtain ⟨h,HL,U⟩ := W
  exact lowerWitness (RealGrid.supply T) ⟨h,(RealGrid.tests T h).1.mpr HL,U⟩

theorem upperPointWitness {F : Family} {T : Point}
    (W : ∃ h, T.U h ∧ Lower F h) : LowerTests (RealGrid.guess T) F := by
  obtain ⟨h,HU,L⟩ := W
  exact upperWitness (RealGrid.supply T) ⟨h,(RealGrid.tests T h).2.mpr HU,L⟩

#print axioms lowerWitness
#print axioms upperWitness
#print axioms lowerPointWitness
#print axioms upperPointWitness
#print axioms agrees
#print axioms unique
#print axioms fromCuts
end CoefficientPole.CompletedSignedLogBracket0400
