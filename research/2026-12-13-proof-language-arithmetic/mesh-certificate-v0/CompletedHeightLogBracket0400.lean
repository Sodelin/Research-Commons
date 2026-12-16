import SignedLogRepresented0350
import ExpEveryRational0350
set_option autoImplicit false
namespace CoefficientPole.CompletedHeightLogBracket0400
open ModulusZone (Value)
open CutHost (Point less rat)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open EndpointMotion (add)
open SignedOrderCore (positive mulPos weak refl)
open LogReciprocity0350 (log)

def logPoint (x : Value) (X : 0<x.v) : Point :=
  CutHost.value (CutShape.cut (LogReciprocity0350.ready X).1 (LogReciprocity0350.ready X).2)

private def half (x : Value) : Value := ⟨x.v,2*x.d,mulPos (positive 1) x.pos⟩

private theorem ltHalf {x : Value} (X : 0<x.v) : lt (half x) x := by
  change x.v*x.d < x.v*(2*x.d)
  rw [Int.mul_left_comm]
  have P := Int.mul_pos X x.pos
  omega

private theorem ltAddOne (x : Value) : lt x (add x (atom 1)) := by
  change x.v*(x.d*1) < (x.v*1+1*x.d)*x.d
  simp only [Int.mul_one,Int.one_mul,Int.add_mul]
  exact Int.lt_add_of_pos_right _ (Int.mul_pos x.pos x.pos)

/-- Every completed target height, with no supplied rational range,
    has a positive rational input bracket. Endpoints straddle 1 so
    the represented reciprocal chart needs no direction assumption. -/
theorem surrounds (T : Point) :
    ∃ (a b : Value) (A : 0<a.v) (B : 0<b.v),
      lt a (atom 1) ∧ lt (atom 1) b ∧ less (logPoint a A) T ∧ less T (logPoint b B) := by
  obtain ⟨l,L⟩ := T.left
  obtain ⟨r,R⟩ := T.right
  obtain ⟨la,lb,LA,LAB,LO,LX,_⟩ := ExpEveryRational0350.every l
  obtain ⟨ra,rb,RA,RAB,RO,RX,_⟩ := ExpEveryRational0350.every r
  have E : ∃ a : Value, 0<a.v ∧ lt a (atom 1) ∧ lt a la := by
    by_cases P : le la (atom 1)
    · exact ⟨half la,LA,TubePatch.smaller (ltHalf LA) P,ltHalf LA⟩
    · have Q : lt (atom 1) la := Int.lt_of_not_ge P
      exact ⟨half (atom 1),by decide,ltHalf (by decide),
        TubePatch.smaller (ltHalf (by decide)) (weak Q)⟩
  have F : ∃ b : Value, 0<b.v ∧ lt (atom 1) b ∧ lt rb b := by
    by_cases P : le (atom 1) rb
    · have Q := ltAddOne rb
      have B := TubePatch.larger P Q
      exact ⟨_,ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (weak B),B,Q⟩
    · have Q : lt rb (atom 1) := Int.lt_of_not_ge P
      exact ⟨atom 2,by decide,by decide,TubePatch.smaller Q (by decide)⟩
  obtain ⟨a,A,A1,AA⟩ := E
  obtain ⟨b,B,B1,BB⟩ := F
  have U := (SignedRationalExp0350.exactTests l a A).1.mp (LX.1 a AA)
  have V := (SignedRationalExp0350.exactTests r b B).2.mp (RX.2 b BB)
  exact ⟨a,b,A,B,A1,B1,⟨l,U,L⟩,⟨r,R,V⟩⟩

theorem upCuts {F G : RelationalTail.Family}
    (SF : RelationalTail.Supply F) (CF : RelationalTail.Cauchy F)
    (SG : RelationalTail.Supply G) (CG : RelationalTail.Cauchy G)
    (H : AnchoredMean.Up F G) :
    ∃ t, RelationalTail.Upper F t ∧ RelationalTail.Lower G t := by
  obtain ⟨k,K,n,N⟩ := H
  have P := mulPos (positive 1) K
  have P4 := mulPos (positive 1) P
  obtain ⟨i,I⟩ := CF (2*(2*k)) P4
  obtain ⟨j,J⟩ := CG (2*(2*k)) P4
  let m := max n (max i j)
  have NM : n≤m := Nat.le_max_left _ _
  have IM : i≤m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have JM : j≤m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  obtain ⟨x,X⟩ := SF m
  obtain ⟨y,Y⟩ := SG m
  have D := RelationalTail.halve (N x y (RelationalTail.lower_cutoff NM X) (RelationalTail.lower_cutoff NM Y))
  refine ⟨RelationalTail.mid x y,⟨_,P4,m,fun w W => ?_⟩,⟨_,P4,m,fun w W => ?_⟩⟩
  · exact (RelationalTail.split D.1 w).resolve_left
      (I w x (RelationalTail.lower_cutoff IM W) (RelationalTail.lower_cutoff IM X))
  · exact (RelationalTail.split D.2 w).resolve_right
      (J y w (RelationalTail.lower_cutoff JM Y) (RelationalTail.lower_cutoff JM W))

/-- Strict monotonicity of the entire signed rational log, including a
    crossing of 1. A genuine rational separator is retained. -/
theorem strict {p q : Value} (P : 0<p.v) (Q : 0<q.v) (PQ : lt p q) :
    less (logPoint p P) (logPoint q Q) := by
  have A : ∃ a : Value, 0<a.v ∧ le a (atom 1) ∧ le a p := by
    by_cases E : le p (atom 1)
    · exact ⟨p,P,E,refl _⟩
    · exact ⟨atom 1,by decide,refl _,weak (Int.lt_of_not_ge E)⟩
  have B : ∃ b : Value, le (atom 1) b ∧ le q b := by
    by_cases E : le (atom 1) q
    · exact ⟨q,E,refl _⟩
    · exact ⟨atom 1,refl _,weak (Int.lt_of_not_ge E)⟩
  obtain ⟨a,AP,A1,AP0⟩ := A
  obtain ⟨b,B1,QB⟩ := B
  have AB := TubePatch.smaller (TubePatch.larger AP0 PQ) QB
  have PB := FamilyFTC.trans (weak PQ) QB
  have AQ := FamilyFTC.trans AP0 (weak PQ)
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HP := ChartFreeDirectedFTC.inside_rat AP0 PB
  let HQ := ChartFreeDirectedFTC.inside_rat AQ QB
  let I := ReciprocalIntegrable0335.integrable AP AB
  have FP := LogSeamCuts0345.ready I O HP
  have FQ := LogSeamCuts0345.ready I O HQ
  obtain ⟨t,U,L⟩ := upCuts FP.1 FP.2 FQ.1 FQ.2
    (RepresentedLogBracket0340.logStrict AP AB O HP HQ (IntrinsicNamedAddition.rational_span AP0 PQ QB))
  have LP := SignedLogRepresented0350.agrees AP AB A1 B1 AP0 PB O HP
  have LQ := SignedLogRepresented0350.agrees AP AB A1 B1 AQ QB O HQ
  exact ⟨t,((FixedSorted.both (LogReciprocity0350.ready P).1 FP.1 LP t).2).mpr U,
    ((FixedSorted.both (LogReciprocity0350.ready Q).1 FQ.1 LQ t).1).mpr L⟩

#print axioms upCuts
#print axioms strict
#print axioms surrounds
end CoefficientPole.CompletedHeightLogBracket0400
