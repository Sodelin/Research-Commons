import CompletedLogDifference0400
import ExponentialProduct0405
import CompletedExpOrder0400
import EulerBracketReadings0345
set_option autoImplicit false
namespace CoefficientPole.CompletedExpContinuity0415
open ModulusZone (Value)
open CutHost (Point rat name)
open MovingWindow (atom Near)
open ClosureTag (Inside)
open MetricChart (Close)
open RealGrid (guess)
open RelationalTail (Late Sep)
open CutAudit (lt)
open NamedGraph (Agree)
open CompletedExpCut0400 (exp)
open CompletedHeightLogBracket0400 (logPoint)

theorem nameGuess (T : Point) : Agree (name T) (guess T) := by
  have G := RealGrid.ready T
  have N := CutHost.name_exact T
  exact (RelationalTail.same_iff N.1 G.1 N.2.1 G.2).mpr
    (fun p => (N.2.2 p).1.trans (RealGrid.tests T p).1.symm)

private theorem directed {a b : Value} {T S : Point}
    (A : 0<a.v) (AB : lt a b) (O : Inside a b (rat (atom 1)))
    (X : Inside a b (exp T)) (Y : Inside a b (exp S))
    {k : Int} (K : 0<k) (N : Close (2*((2*(2*k))*b.v)) (name T) (name S)) :
    ∃ n, ∀ x y, Late (guess (exp T)) n x → Late (guess (exp S)) n y → ¬ Sep k x y := by
  let j := 2*(2*k)
  have K2 : 0<2*k := Int.mul_pos (by decide) K
  have J : 0<j := Int.mul_pos (by decide) K2
  obtain ⟨l,L⟩ := (exp T).left
  obtain ⟨u,U⟩ := (exp T).right
  obtain ⟨p,q,P,Q,PQ⟩ := CutMesh.narrow (exp T).core L U J
  obtain ⟨v,V⟩ := (exp S).left
  obtain ⟨w,W⟩ := (exp S).right
  obtain ⟨r,s,R,S1,RS⟩ := CutMesh.narrow (exp S).core V W J
  have P' : Near j p q :=
    ⟨PQ,fun H => Int.not_le_of_gt (CutAudit.separated (exp T).core P Q) (Int.le_of_lt (RelationalTail.pos J H))⟩
  have R' : Near j r s :=
    ⟨RS,fun H => Int.not_le_of_gt (CutAudit.separated (exp S).core R S1) (Int.le_of_lt (RelationalTail.pos J H))⟩
  obtain ⟨n,F⟩ := EulerBracketReadings0345.eventually J P Q P'
  obtain ⟨m,G⟩ := EulerBracketReadings0345.eventually J R S1 R'
  have RT := CutHost.name_exact T
  have RR := CutHost.name_exact S
  have I := ExponentialProduct0405.rateOn A AB O X (CompletedDeductiveExp0400.every T)
  have M := ExponentialProduct0405.rateOn A AB O Y (CompletedDeductiveExp0400.every S)
  have E := CompletedLogDifference0400.noInnerGap A AB O X Y Q R
    ⟨RT.1,RT.2.1⟩ ⟨RR.1,RR.2.1⟩ I M J N
  refine ⟨max n m,?_⟩
  intro x y LX LY SepXY
  have NX := (F x (RelationalTail.lower_cutoff (Nat.le_max_left ..) LX)).2.2.2.1
  have NY := (G y (RelationalTail.lower_cutoff (Nat.le_max_right ..) LY)).2.2.1.1
  rcases RelationalTail.split SepXY q with D|D
  · exact NX (SignedOrderCore.tri D (Int.mul_le_mul_of_nonneg_right
      (show 2*k≤j by dsimp [j]; omega) (Int.le_of_lt (Int.sub_pos_of_lt (RelationalTail.pos K2 D)))))
  rcases RelationalTail.split D r with D|D
  · exact E D
  · exact NY D

theorem onChart {a b : Value} {T S : Point}
    (A : 0<a.v) (AB : lt a b) (O : Inside a b (rat (atom 1)))
    (X : Inside a b (exp T)) (Y : Inside a b (exp S))
    {k : Int} (K : 0<k) (N : Close (2*((2*(2*k))*b.v)) (name T) (name S)) :
    Close k (guess (exp T)) (guess (exp S)) := by
  obtain ⟨n,F⟩ := directed A AB O X Y K N
  obtain ⟨m,G⟩ := directed A AB O Y X K (NamedContinuity.reverse N)
  exact ⟨max n m,fun x y LX LY =>
    ⟨F x y (RelationalTail.lower_cutoff (Nat.le_max_left ..) LX) (RelationalTail.lower_cutoff (Nat.le_max_left ..) LY),
     G y x (RelationalTail.lower_cutoff (Nat.le_max_right ..) LY) (RelationalTail.lower_cutoff (Nat.le_max_right ..) LX)⟩⟩

theorem localChart (T : Point) :
    ∃ a b : Value, 0<a.v ∧ lt a b ∧ Inside a b (rat (atom 1)) ∧ Inside a b (exp T) ∧
      ∃ w : Int, 0<w ∧ ∀ S : Point, Close w (guess T) (guess S) →
        (exp S).L a ∧ (exp S).U b ∧ Inside a b (exp S) := by
  obtain ⟨a,b,A,A1,B1,L,U⟩ := CompletedExpCut0400.chart T
  have AL := (CompletedExpCut0400.lowerTest A).mp L
  have BP := ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (Int.le_of_lt B1)
  have BU := (CompletedExpCut0400.upperTest BP).mp U
  obtain ⟨l,LU,TL⟩ := AL
  obtain ⟨u,TU,UL⟩ := BU
  obtain ⟨w,WP,H⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower TL) (RealGrid.upper TU)
  refine ⟨a,b,A,TubePatch.smaller A1 (Int.le_of_lt B1),
    ChartFreeDirectedFTC.inside_rat (Int.le_of_lt A1) (Int.le_of_lt B1),
    ProductChart0405.insideFromCuts L U,w,WP,?_⟩
  intro S N
  have C := H _ N
  have L0 := (CompletedExpCut0400.lowerTest A).mpr ⟨l,LU,(RealGrid.tests S l).1.mp C.1⟩
  have U0 := (CompletedExpCut0400.upperTest BP).mpr ⟨u,(RealGrid.tests S u).2.mp C.2,UL⟩
  exact ⟨L0,U0,ProductChart0405.insideFromCuts L0 U0⟩

theorem continuous (T : Point) {k : Int} (K : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ S : Point, Close m (guess T) (guess S) →
      Close k (guess (exp T)) (guess (exp S)) := by
  obtain ⟨a,b,A,AB,O,X,w,W,H⟩ := localChart T
  let c := 2*((2*(2*k))*b.v)
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  have C : 0<c := Int.mul_pos (by decide) (Int.mul_pos
    (Int.mul_pos (by decide) (Int.mul_pos (by decide) K)) BP)
  have C2 : 0<2*c := Int.mul_pos (by decide) C
  have C4 : 0<2*(2*c) := Int.mul_pos (by decide) C2
  refine ⟨max w (2*(2*c)),Int.lt_of_lt_of_le W (Int.le_max_left ..),?_⟩
  intro S N
  have Y := (H S (NamedContinuity.clip W (Int.le_max_left ..) N)).2.2
  have R := NamedContinuity.clip C4 (Int.le_max_right ..) N
  have D := NamedContinuity.join (RealGrid.supply T)
    (NamedContinuity.close_of_agree (nameGuess T) C4) R
  have E := NamedContinuity.join (RealGrid.supply S) D
    (NamedContinuity.reverse (NamedContinuity.close_of_agree (nameGuess S) C2))
  exact onChart A AB O X Y K E

#print axioms nameGuess
#print axioms localChart
#print axioms onChart
#print axioms continuous
end CoefficientPole.CompletedExpContinuity0415
