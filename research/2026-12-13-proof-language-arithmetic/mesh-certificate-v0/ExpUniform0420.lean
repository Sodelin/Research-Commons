import ActualExpDerivative0415
set_option autoImplicit false
namespace CoefficientPole.ExpUniform0420
open ModulusZone (Value)
open CutHost (Point rat less name)
open CutAudit (lt)
open ClosureTag (Inside)
open MetricChart (Close)
open RealGrid (guess)
open MovingWindow (atom)
open RelationalTail (Late lower_cutoff)
open CompletedExpCut0400 (exp)

def HeightWindow (l u : Value) (T : Point) : Prop :=
  ¬less T (rat l) ∧ ¬less (rat u) T

/-- Both edge exponentials supply the same output chart for every
    completed height in the interval, including its closed endpoints. -/
theorem practicalChart (l u : Value) :
    ∃ a b : Value, 0<a.v ∧ lt a b ∧ Inside a b (rat (atom 1)) ∧
      ∀ T : Point, HeightWindow l u T → (exp T).L a ∧ (exp T).U b ∧ Inside a b (exp T) := by
  obtain ⟨a,_,A,A1,_,AL,_⟩ := CompletedExpCut0400.chart (rat l)
  obtain ⟨_,b,_,_,B1,_,BU⟩ := CompletedExpCut0400.chart (rat u)
  refine ⟨a,b,A,TubePatch.smaller A1 (Int.le_of_lt B1),
    ChartFreeDirectedFTC.inside_rat (Int.le_of_lt A1) (Int.le_of_lt B1),?_⟩
  intro T H
  have L : (exp T).L a := CutHost.left.mp <|
    (CutHost.cotrans (CutHost.left.mpr AL) (exp T)).resolve_right
      (fun E => H.1 (CompletedExpOrder0400.reflect E))
  have U : (exp T).U b := CutHost.right.mp <|
    (CutHost.cotrans (CutHost.right.mpr BU) (exp T)).resolve_left
      (fun E => H.2 (CompletedExpOrder0400.reflect E))
  exact ⟨L,U,ProductChart0405.insideFromCuts L U⟩

private theorem changeNames {T S : Point} {k : Int} (K : 0<k)
    (C : Close (2*(2*k)) (guess T) (guess S)) : Close k (name T) (name S) := by
  have K2 : 0 < 2*k := Int.mul_pos (by decide) K
  have K4 : 0 < 2*(2*k) := Int.mul_pos (by decide) K2
  have D := NamedContinuity.join (RealGrid.supply T)
    (NamedContinuity.close_of_agree (CompletedExpContinuity0415.nameGuess T) K4) C
  exact NamedContinuity.join (RealGrid.supply S) D
    (NamedContinuity.reverse (NamedContinuity.close_of_agree (CompletedExpContinuity0415.nameGuess S) K2))

/-- Quantified before either input: one concrete modulus on the
    entire bounded completed height interval. -/
theorem uniform (l u : Value) :
    ∃ b : Value, 0<b.v ∧
      ∀ (k : Int), 0<k → ∀ T S,
        HeightWindow l u T → HeightWindow l u S →
        Close (2*(2*(2*((2*(2*k))*b.v)))) (guess T) (guess S) →
        Close k (guess (exp T)) (guess (exp S)) := by
  obtain ⟨a,b,A,AB,O,H⟩ := practicalChart l u
  have BP := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  refine ⟨b,BP,fun k K T S HT HS C => ?_⟩
  have M : 0<2*((2*(2*k))*b.v) := Int.mul_pos (by decide) <|
    Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos (by decide) K)) BP
  exact CompletedExpContinuity0415.onChart A AB O (H T HT).2.2 (H S HS).2.2 K (changeNames M C)

/-- Any sufficiently late ordinate read at any input in the bounded
    height interval lies strictly inside the same positive rational band. -/
theorem valueBand (l u : Value) :
    ∃ a b : Value, 0<a.v ∧ lt a b ∧
      ∀ T, HeightWindow l u T → ∃ n, ∀ x,
        Late (guess (exp T)) n x → lt a x ∧ lt x b := by
  obtain ⟨a,b,A,AB,_,H⟩ := practicalChart l u
  refine ⟨a,b,A,AB,fun T HT => ?_⟩
  obtain ⟨L,U,_⟩ := H T HT
  obtain ⟨n,N⟩ := RealGrid.left L
  obtain ⟨m,M⟩ := RealGrid.right U
  exact ⟨max n m,fun x X => ⟨N x (lower_cutoff (Nat.le_max_left ..) X),M x (lower_cutoff (Nat.le_max_right ..) X)⟩⟩

#print axioms practicalChart
#print axioms uniform
#print axioms valueBand
end CoefficientPole.ExpUniform0420
