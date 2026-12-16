import LocalLayerForwardFTC0235
set_option autoImplicit false
namespace LocalAccumulationRecode0240
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open TubeFTC (NameGraph graph Exact Solid solid center stageLe)
open WindowSlope (le)
open CutHost (Point rat)
open RateGate (Ready)
open TubeSlope (rate secant)
open RealWindow (Span)
open RealGrid (guess)
open MetricChart (Close)
open NamedGraph (Agree)
open MixedMesh (stage)
open SignedOrderCore (weak noLt positive)
variable {H : NameGraph} {a b c d : Value} {T Z X Y : Point}

theorem widenExact (A : le a c) (B : le d b) (E : Exact H c d T Z) :
    Exact H a b T Z := by
  intro k K p q l u P Q L U
  obtain ⟨x,y,C,D,G,PX,XQ,LY,YU⟩ := E k K p q l u P Q L U
  exact ⟨x,y,FamilyFTC.trans A C,FamilyFTC.trans D B,G,PX,XQ,LY,YU⟩

theorem narrowExact (C : T.L c) (D : T.U d) (E : Exact H a b T Z) :
    Exact H c d T Z := by
  intro k K p q l u P Q L U
  obtain P|P := Int.le_total (p.v*c.d) (c.v*p.d)
  · obtain Q|Q := Int.le_total (q.v*d.d) (d.v*q.d)
    · obtain ⟨x,y,_,_,G,CX,XQ,LY,YU⟩ := E k K c q l u C ‹T.U q› L U
      exact ⟨x,y,weak CX,FamilyFTC.trans (weak XQ) Q,G,
        Int.lt_of_not_ge (fun N => Int.not_le_of_gt CX (FamilyFTC.trans N P)),XQ,LY,YU⟩
    · obtain ⟨x,y,_,_,G,CX,XD,LY,YU⟩ := E k K c d l u C D L U
      exact ⟨x,y,weak CX,weak XD,G,
        Int.lt_of_not_ge (fun N => Int.not_le_of_gt CX (FamilyFTC.trans N P)),
        Int.lt_of_not_ge (fun N => Int.not_le_of_gt XD (FamilyFTC.trans Q N)),LY,YU⟩
  · obtain Q|Q := Int.le_total (q.v*d.d) (d.v*q.d)
    · obtain ⟨x,y,_,_,G,PX,XQ,LY,YU⟩ := E k K p q l u ‹T.L p› ‹T.U q› L U
      exact ⟨x,y,FamilyFTC.trans P (weak PX),FamilyFTC.trans (weak XQ) Q,G,PX,XQ,LY,YU⟩
    · obtain ⟨x,y,_,_,G,PX,XD,LY,YU⟩ := E k K p d l u ‹T.L p› D L U
      exact ⟨x,y,FamilyFTC.trans P (weak PX),weak XD,G,PX,
         Int.lt_of_not_ge (fun N => Int.not_le_of_gt XD (FamilyFTC.trans Q N)),LY,YU⟩

theorem widenTree (A : le a c) (B : le d b) {k : Int} {F : Family}
    (E : Solid H c d k X Y F) : Solid H a b k X Y F := by
  induction E with
  | leaf O W G E => exact .leaf O W G (widenExact A B E)
  | join _ _ L R => exact .join L R

theorem narrowTree {k : Int} {F : Family} (K : 0<k) (E : Solid H a b k X Y F)
    (C : X.L c) (D : Y.U d) : Solid H c d k X Y F := by
  induction E with
  | leaf O W G E => exact .leaf O W G (narrowExact (G.1 _ C) (G.2 _ D) E)
  | @join X Y Z _ _ L R HL HR =>
    have XY := GridReadout.ordered (TubeFTC.realize L K)
    have YZ := GridReadout.ordered (TubeFTC.realize R K)
    have CY : Y.L c := CutHost.left.mp (CutHost.trans (CutHost.left.mpr C) XY)
    have DY : Y.U d := CutHost.right.mp (CutHost.trans YZ (CutHost.right.mpr D))
    exact .join (HL C DY) (HR CY D)
theorem solidLate (A : le a c) (B : le d b) (C : X.L c) (D : Y.U d)
    {n : Nat} {v : Value} : Late (solid H a b X Y) n v ↔ Late (solid H c d X Y) n v := by
  constructor <;> rintro ⟨i,N,F,E,U⟩
  · exact ⟨i,N,F,narrowTree (positive i) E C D,U⟩
  · exact ⟨i,N,F,widenTree A B E,U⟩

theorem solidReady (A : le a c) (B : le d b) (C : X.L c) (D : Y.U d)
    (W : Ready (solid H c d X Y)) : Ready (solid H a b X Y) := by
  constructor
  · intro n
    obtain ⟨v,V⟩ := W.1 n
    exact ⟨v,(solidLate A B C D).mpr V⟩
  · intro k K
    obtain ⟨i,I⟩ := W.2 k K
    exact ⟨i,fun x y VX VY => I x y ((solidLate A B C D).mp VX) ((solidLate A B C D).mp VY)⟩

theorem rateLate (A : le a c) (B : le d b) (C : X.L c) (D : Y.U d)
    {n : Nat} {v : Value} : Late (rate H a b X Y) n v ↔ Late (rate H c d X Y) n v := by
  constructor <;> intro R
  · obtain ⟨x,f,y,g,X,F,Y,G,Q,V⟩ := PrimitiveRate.late.mp R
    exact PrimitiveRate.late.mpr ⟨x,f,y,g,X,F,Y,(solidLate A B C D).mp G,Q,V⟩
  · obtain ⟨x,f,y,g,X,F,Y,G,Q,V⟩ := PrimitiveRate.late.mp R
    exact PrimitiveRate.late.mpr ⟨x,f,y,g,X,F,Y,(solidLate A B C D).mpr G,Q,V⟩

theorem independent {W : Point}
    (A : le a c) (B : le d b) (C : X.L c) (D : Y.U d)
    (I : Ready (solid H c d X Y)) (F : Ready (solid H a b W X)) (G : Ready (solid H a b W Y)) :
    Agree (rate H c d X Y) (secant H a b W X Y) := by
  have J := solidReady A B C D I
  have E := TubeSlope.agree J F G (TubeSlope.exact F.1 J.1)
  constructor
  · intro k K
    obtain ⟨n,N⟩ := E.1 k K
    exact ⟨n,fun u v U V => N u v ((rateLate A B C D).mpr U) V⟩
  · intro k K
    obtain ⟨n,N⟩ := E.2 k K
    exact ⟨n,fun u v U V => N u v U ((rateLate A B C D).mpr V)⟩

/-- Strict containment eventually makes the ambient and local center
    names read exactly the same ordinates; no derivative moduli enter. -/
theorem centerLate (A : le a c) (B : le d b) (C : T.L c) (D : T.U d) :
    ∃ m, ∀ n, m≤n → ∀ v, Late (center H a b T) n v ↔ Late (center H c d T) n v := by
  obtain ⟨l,L⟩ := RealGrid.left C
  obtain ⟨r,R⟩ := RealGrid.right D
  refine ⟨max l r,fun n N v => ?_⟩
  constructor <;> rintro ⟨i,I,x,X,P,Q,G⟩
  · have LX := L _ (lower_cutoff (Nat.le_trans (Nat.le_max_left l r) (Nat.le_trans N I)) X)
    have RX := R _ (lower_cutoff (Nat.le_trans (Nat.le_max_right l r) (Nat.le_trans N I)) X)
    exact ⟨i,I,x,X,weak LX,weak RX,G⟩
  · exact ⟨i,I,x,X,FamilyFTC.trans A P,FamilyFTC.trans Q B,G⟩

theorem centerReady (A : le a c) (B : le d b) (C : T.L c) (D : T.U d)
    (I : Ready (center H c d T)) : Ready (center H a b T) := by
  obtain ⟨m,M⟩ := centerLate (H:=H) A B C D
  constructor
  · intro n
    obtain ⟨v,V⟩ := I.1 (max m n)
    exact ⟨v,lower_cutoff (Nat.le_max_right m n) ((M _ (Nat.le_max_left m n) _).mpr V)⟩
  · intro k K
    obtain ⟨n,N⟩ := I.2 k K
    refine ⟨max m n,fun u v U V => ?_⟩
    have E := M (max m n) (Nat.le_max_left m n)
    exact N u v (lower_cutoff (Nat.le_max_right m n) ((E _).mp U))
      (lower_cutoff (Nat.le_max_right m n) ((E _).mp V))

theorem forward (A : le a c) (B : le d b) (C : T.L c) (D : T.U d)
    (W : Ready (solid H c d (rat c) (rat d)))
    (F : LocalLayerForwardFTC0235.LocalFine H c d T) :
    Ready (center H a b T) ∧
    ∃ Z, Exact H a b T Z ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, CutHost.less X Y →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Ready (solid H a b X Y) ∧ Close k (guess Z) (rate H a b X Y) ∧
        ∀ O, Ready (solid H a b O X) → Ready (solid H a b O Y) →
          Close k (guess Z) (secant H a b O X Y) := by
  have J : ClosureTag.Inside c d T := ⟨fun p P => CutAudit.down T.core (weak P) C,
    fun q Q => CutAudit.up T.core (weak Q) D⟩
  have W' := centerReady A B C D (LocalLayerForwardFTC0235.forward W J F).1
  obtain ⟨Z,E,_,_,L⟩ := TubeSlope.forward W'
  refine ⟨W',Z,E,?_⟩
  intro k K
  obtain ⟨m,MP,M⟩ := L k K
  obtain ⟨r,RP,R⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower C) (RealGrid.upper D)
  have HM : m≤m+r := by omega
  have HR : r≤m+r := by omega
  refine ⟨m+r,Int.lt_of_lt_of_le MP HM,fun X Y XY CX DY => ?_⟩
  have HX := (RealGrid.tests X c).1.mp (R _ (NamedContinuity.clip RP HR CX)).1
  have HY := (RealGrid.tests Y d).2.mp (R _ (NamedContinuity.clip RP HR DY)).2
  have S : Span c d X Y := ⟨fun p P => CutAudit.down X.core (weak P) HX,XY,
    fun q Q => CutAudit.up Y.core (weak Q) HY⟩
  have N := solidReady A B HX HY (TubeSlope.restriction W S)
  exact ⟨N,M X Y N (NamedContinuity.clip MP HM CX) (NamedContinuity.clip MP HM DY)⟩

#print axioms solidLate
#print axioms rateLate
#print axioms independent
#print axioms centerReady
#print axioms forward
end LocalAccumulationRecode0240
