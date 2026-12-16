import CompletedSignedLogBracket0400
set_option autoImplicit false
namespace CoefficientPole.CompletedLogDifference0400
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Sep)
open NamedGraph (Agree constant)
open MovingWindow (atom)
open PiecewiseMesh (pair)
open PrimitiveIncrement (difference)
open CalibrationCharacterization (Ready)
open WindowSlope (area le)
open CutAudit (lt)
open ClosureTag (Inside)
open CutHost (Point)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open RationalProgram (inv)

/-- Recover the name of an actual seam increment from two independent
    completed endpoint values. Neither endpoint value is rational. -/
theorem familyDifference {F D W H G : Family}
    (RF : Ready F) (RD : Ready D) (RW : Ready W)
    (HF : Agree F H) (WG : Agree W G) (S : Agree (pair F D) W) :
    Agree D (difference G H) := by
  have E : MovingSeam.Exact F D (pair F D) := by
    intro n
    obtain ⟨x,X⟩ := RF.1 n
    obtain ⟨y,Y⟩ := RD.1 n
    exact ⟨x,y,X,Y,PiecewiseMesh.assemble X Y⟩
  have A := PrimitiveIncrement.exact_increment E RF.2 RD.2 (PiecewiseMesh.close RF.2 RD.2)
  have B := PrimitiveIncrement.congr S ⟨RF.2,RF.2⟩
  have C := PrimitiveIncrement.congr WG HF
  exact NamedGraph.trans A.1 ⟨A.2.2.2,A.2.2.1⟩
    (NamedGraph.trans (PrimitiveIncrement.supply RW.1 RF.1) B C)

theorem representedDifference {a b : Value} {O X Y : Point} {H G : Family}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (F : Agree (intrinsic graph HO HX) H) (W : Agree (intrinsic graph HO HY) G) :
    Agree (intrinsic graph HX HY) (difference G H) := by
  have I := integrable A AB
  exact familyDifference (LogSeamCuts0345.ready I HO HX) (LogSeamCuts0345.ready I HX HY)
    (LogSeamCuts0345.ready I HO HY) F W (IntrinsicDirectedAnchor.intrinsic_cocycle I HO HX HY)

private theorem constReady (x : Value) : Ready (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,?_⟩⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ E
  exact Int.lt_irrefl _ (RelationalTail.pos J E)

/-- Exact completed height-difference floor from inner rational endpoint
    cuts, on a common positive chart. -/
theorem innerFloor {a b p q : Value} {O X Y : Point} {H G : Family}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (XY : CutHost.less X Y) (P : X.U p) (Q : Y.L q)
    (RH : Ready H) (RG : Ready G)
    (F : Agree (intrinsic graph HO HX) H) (W : Agree (intrinsic graph HO HY) G) :
    Below (constant (area p q (inv b))) (difference G H) := by
  have I := integrable A AB
  have D := representedDifference A AB HO HX HY F W
  have S : RealWindow.Span a b X Y := ⟨HX.1,XY,HY.2⟩
  have E := PaddedAnchorChart.strict (anchor_left a) I HX HY S
  let c := area p q (inv b)
  have Cap : Below (constant c) (intrinsic graph HX HY) := by
    intro j J
    obtain ⟨n,N⟩ := E.2 j J
    obtain ⟨w,W,L⟩ := RepresentedLogBracket0340.cofinalFloor A AB S P Q n
    refine ⟨n,?_⟩
    rintro _ x ⟨_,_,rfl⟩ X R
    exact N w x W X (CutMesh.right J L R)
  exact (RelationalTail.compare_iff (constReady c).1 (PrimitiveIncrement.supply RG.1 RH.1)
    (constReady c).2 (PrimitiveIncrement.below RG.2 RH.2)).mpr
      (fun p L => RelationalTail.lower_transfer (LogSeamCuts0345.ready I HX HY).1 D.1
        (RelationalTail.lower_transfer (constReady c).1 Cap L))

/-- Outer rational cuts instead give the exact upper bound. -/
theorem outerCap {a b p q : Value} {O X Y : Point} {H G : Family}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (XY : CutHost.less X Y) (P : X.L p) (Q : Y.U q)
    (RH : Ready H) (RG : Ready G)
    (F : Agree (intrinsic graph HO HX) H) (W : Agree (intrinsic graph HO HY) G) :
    Below (difference G H) (constant (area p q (inv a))) := by
  have I := integrable A AB
  have D := representedDifference A AB HO HX HY F W
  have S : RealWindow.Span a b X Y := ⟨HX.1,XY,HY.2⟩
  let c := area p q (inv a)
  have B := (RepresentedLogBracket0340.intrinsicBounds A AB HX HY S P Q).2
  have SG := PrimitiveIncrement.supply RG.1 RH.1
  have CG := PrimitiveIncrement.below RG.2 RH.2
  exact (RelationalTail.compare_iff SG (constReady c).1 CG (constReady c).2).mpr
    (fun p L => RelationalTail.lower_transfer (LogSeamCuts0345.ready I HX HY).1 B
      (RelationalTail.lower_transfer SG D.2 L))

/-- Nearby completed log heights rule out a large open rational gap
    between their antecedents: explicit inverse continuity in cut form. -/
theorem noInnerGap {a b p q : Value} {O X Y : Point} {H G : Family}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b O) (HX : Inside a b X) (HY : Inside a b Y)
    (P : X.U p) (Q : Y.L q) (RH : Ready H) (RG : Ready G)
    (F : Agree (intrinsic graph HO HX) H) (W : Agree (intrinsic graph HO HY) G)
    {j : Int} (J : 0<j) (N : MetricChart.Close (2*(j*b.v)) H G) : ¬Sep j p q := by
  intro PQ
  have L := RelationalTail.pos J PQ
  have XY : CutHost.less X Y := ⟨q,CutAudit.up X.core (Int.le_of_lt L) P,Q⟩
  have C := innerFloor A AB HO HX HY XY P Q RH RG F W
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  let k := j*b.v
  have K : 0<k := Int.mul_pos J BP
  have K2 := Int.mul_pos (show (0:Int)<2 by decide) K
  let c := area p q (inv b)
  have E : Sep k (atom 0) c := by
    change Sep (j*b.v) (atom 0) (area p q (inv b))
    rw [ReciprocalOrder0330.invPos BP]
    change (1:Int)*((q.d*p.d)*b.v) ≤ (j*b.v)*(((q.v*p.d-p.v*q.d)*b.d)*1-0*((q.d*p.d)*b.v))
    simp only [Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]
    have G := Int.mul_le_mul_of_nonneg_right PQ (Int.le_of_lt BP)
    have T : (1:Int)≤b.d := Int.add_one_le_iff.mpr b.pos
    have D := Int.mul_pos K (Int.sub_pos_of_lt L)
    have R := Int.mul_le_mul_of_nonneg_left T (Int.le_of_lt D)
    exact Int.le_trans
      (by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using G)
      (by simpa only [Int.mul_one,Int.mul_assoc,k] using R)
  obtain ⟨n,NB⟩ := C (2*k) K2
  obtain ⟨m,MB⟩ := N
  let s := max n m
  obtain ⟨h,HS⟩ := RH.1 s
  obtain ⟨g,GS⟩ := RG.1 s
  let d := EndpointMotion.add g (OrientedCut.neg h)
  have D : RelationalTail.Late (difference G H) s d :=
    PrimitiveIncrement.late.mpr ⟨g,h,GS,HS,rfl⟩
  rcases RelationalTail.split E d with A'|B'
  · have Z : AdjacentSplice.Same (EndpointMotion.add h (OrientedCut.neg h)) (atom 0) := by
      simp only [AdjacentSplice.Same,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,atom,
        Int.mul_one,Int.zero_mul,Int.neg_mul]
      exact PairArithmetic.inverse _
    exact (MB h g (RelationalTail.lower_cutoff (Nat.le_max_right ..) HS)
      (RelationalTail.lower_cutoff (Nat.le_max_right ..) GS)).1
      ((FamilyFTC.shiftSep h g (OrientedCut.neg h) _).mp (GaugeReplay.carrySep Z.symm rfl A'))
  · exact NB c d ⟨n,Nat.le_refl _,rfl⟩ (RelationalTail.lower_cutoff (Nat.le_max_left ..) D) B'

#print axioms noInnerGap
#print axioms familyDifference
#print axioms representedDifference
#print axioms innerFloor
#print axioms outerCap
end CoefficientPole.CompletedLogDifference0400
