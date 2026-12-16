import CompletedLogProduct0405
import ReciprocalCutPoint0350
import CofinalSameAgreement0215
import CompletedLogDifference0400
set_option autoImplicit false
namespace CoefficientPole.ProductReciprocal0405
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open MovingWindow (Near atom)
open RelationalTail (Late)
open NamedGraph (Agree)
open RationalProgram (inv)
open AdjacentSplice (Same)
open ReciprocalOrder0330 (invPositive pointPositive involution)
local notation "M" => RealLinear.mul

private theorem clip {X : Point} {a b : Value} (AL : X.L a) (BU : X.U b)
    {k : Int} (K : 0<k) : ∃ p q, le a p ∧ le q b ∧ X.L p ∧ X.U q ∧ Near k p q := by
  obtain ⟨x,y,X0,Y0,N⟩ := CutMesh.narrow X.core AL BU K
  have L : ∃ p, le a p ∧ X.L p ∧ le x p := by
    by_cases H : le a x
    · exact ⟨x,H,X0,Int.le_refl _⟩
    · exact ⟨a,Int.le_refl _,AL,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  have U : ∃ q, X.U q ∧ le q b ∧ le q y := by
    by_cases H : le y b
    · exact ⟨y,Y0,H,Int.le_refl _⟩
    · exact ⟨b,BU,Int.le_refl _,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  obtain ⟨p,P,PX,XP⟩ := L
  obtain ⟨q,QX,Q,QY⟩ := U
  exact ⟨p,q,P,Q,PX,QX,fun H => N (CutMesh.left K XP (CutMesh.right K QY H)),
    fun H => Int.not_le_of_gt (RelationalTail.pos K H) (Int.le_of_lt (CutAudit.separated X.core PX QX))⟩

/-- A common exact witness is available at arbitrarily high precision,
    even though the actual product name allows independent reads. -/
theorem cofinal {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v) (L : X.L a) (U : X.U b) (n : Nat) :
    ∃ x, 0<x.v ∧ Late (RealGrid.guess X) n x ∧
      Late (RealGrid.guess (ReciprocalCutPoint0350.point A B L U)) n (inv x) := by
  let j := MixedMesh.stage n
  have J : 0<j := SignedOrderCore.positive n
  have K := Int.mul_pos J (Int.mul_pos a.pos a.pos)
  obtain ⟨p,q,AP,QB,P,Q,N⟩ := clip L U (Int.lt_of_lt_of_le J (Int.le_max_left j (j*(a.d*a.d))))
  have PQ := Int.le_of_lt (CutAudit.separated X.core P Q)
  have AQ := Spike.Stack.transV AP PQ
  have PB := Spike.Stack.transV PQ QB
  have PP := pointPositive A AP
  have QP := pointPositive A AQ
  have JN := FiniteModulusSum.monotone J (Int.le_max_left j (j*(a.d*a.d))) N
  have KN := FiniteModulusSum.monotone K (Int.le_max_right j (j*(a.d*a.d))) N
  have R := ReciprocalOrder0330.fineAt A j p q ⟨AP,PB⟩ ⟨AQ,QB⟩ KN
  have PR := (ReciprocalCutPoint0350.upper A B L U (invPositive PP)).mpr (by rw [involution PP]; exact P)
  have QR := (ReciprocalCutPoint0350.lower A B L U (invPositive QP)).mpr (by rw [involution QP]; exact Q)
  exact ⟨p,PP,⟨n,Nat.le_refl _,p,q,P,Q,JN.1,Int.le_refl _,PQ⟩,
    ⟨n,Nat.le_refl _,inv q,inv p,QR,PR,R.2,(ReciprocalOrder0330.order_iff PP QP).mpr PQ,Int.le_refl _⟩⟩

theorem inverse {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v) (L : X.L a) (U : X.U b) :
    CutHost.Same (ProductPoint0405.point X (ReciprocalCutPoint0350.point A B L U)) (rat (atom 1)) := by
  let Y := ReciprocalCutPoint0350.point A B L U
  have P := ProductPoint0405.ready X Y
  have Q := RealGrid.ready (rat (atom 1))
  have E : Agree (ProductPoint0405.samples X Y) (RealGrid.guess (rat (atom 1))) := by
    apply CofinalSameAgreement0215.agree P.2 Q.2
    intro n
    obtain ⟨x,XP,X0,Y0⟩ := cofinal A B L U n
    exact ⟨M x (inv x),atom 1,ProductPoint0405.fromCoordinates X0 Y0,RealGrid.fixed (atom 1) n,
      RationalProgram.inv_exact x.pos (.inl (by
        have T : (1:Int)≤x.v := Int.add_one_le_iff.mpr XP
        simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left T (Int.le_of_lt x.pos)))⟩
  intro p
  have D := FixedSorted.both P.1 Q.1 E p
  exact ⟨D.1.trans (RealGrid.tests (rat (atom 1)) p).1,
    D.2.trans (RealGrid.tests (rat (atom 1)) p).2⟩

private theorem constZero :
    RelationalTail.Supply (NamedGraph.constant (atom 0)) ∧ RelationalTail.Cauchy (NamedGraph.constant (atom 0)) := by
  refine ⟨fun n => ⟨atom 0,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,?_⟩⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ P
  exact Int.lt_irrefl _ (RelationalTail.pos J P)

private theorem reverseDifference {F : RelationalTail.Family} (R : CalibrationCharacterization.Ready F) :
    Agree (PrimitiveIncrement.difference (NamedGraph.constant (atom 0)) F) (OrientedCut.reverse F) := by
  apply CofinalSameAgreement0215.agree (PrimitiveIncrement.below constZero.2 R.2) (OrientedCut.cauchy R.2)
  intro n
  obtain ⟨s,S⟩ := R.1 n
  refine ⟨_,_,PrimitiveIncrement.late.mpr ⟨atom 0,s,⟨n,Nat.le_refl _,rfl⟩,S,rfl⟩,
    OrientedCut.late.mpr ⟨s,S,rfl⟩,?_⟩
  rw [Spike.Stack.ze]
  rfl

open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open ProductChart0405 (insideFromCuts)

/-- Completed reciprocal sign law, obtained from actual completed
    multiplication and exact cancellation, not from shared rational samples of two independent names. -/
theorem reverseLog {X : Point} {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v) (L : X.L l) (U : X.U u) :
    let Y := ReciprocalCutPoint0350.point L0 U0 L U
    ∃ (a b : Value) (A : 0<a.v) (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
      (XL : X.L a) (XU : X.U b) (YL : Y.L a) (YU : Y.U b),
      let O := ChartFreeDirectedFTC.inside_rat A1 B1
      Agree (intrinsic graph O (insideFromCuts YL YU))
        (OrientedCut.reverse (intrinsic graph O (insideFromCuts XL XU))) := by
  let Y := ReciprocalCutPoint0350.point L0 U0 L U
  have X0 : less (rat (atom 0)) X := CutHost.left.mpr (CutAudit.down X.core (by change (0:Int)*l.d≤l.v*1; simp only [Int.zero_mul,Int.mul_one]; exact Int.le_of_lt L0) L)
  have Y0 : less (rat (atom 0)) Y :=
    CutHost.left.mpr (CutAudit.down Y.core
      (by change (0:Int)*(inv u).d≤(inv u).v*1; simp only [Int.zero_mul,Int.mul_one]; exact Int.le_of_lt (invPositive U0))
      (ReciprocalCutPoint0350.endpoints L0 U0 L U).1)

  obtain ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,ZL,ZU,P⟩ := CompletedLogProduct0405.commonChart X0 Y0
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HX := insideFromCuts XL XU
  let HY := insideFromCuts YL YU
  let HZ := insideFromCuts ZL ZU
  have I := integrable A AB
  have E := inverse L0 U0 L U
  have Z := PaddedAnchorChart.directed_read (anchor_left a) I O HZ (.equal (fun p => ⟨(E p).1.symm,(E p).2.symm⟩))
  change Agree (intrinsic graph O HZ) (NamedGraph.constant (atom 0)) at Z
  have RF := LogSeamCuts0345.ready I O HX
  have RD := LogSeamCuts0345.ready I O HY
  have RW := LogSeamCuts0345.ready I O HZ
  have F := CompletedLogDifference0400.familyDifference RF RD RW ⟨RF.2,RF.2⟩ Z P
  exact ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,
    NamedGraph.trans (PrimitiveIncrement.supply constZero.1 RF.1) F (reverseDifference RF)⟩

#print axioms reverseLog
#print axioms cofinal
#print axioms inverse
end CoefficientPole.ProductReciprocal0405
