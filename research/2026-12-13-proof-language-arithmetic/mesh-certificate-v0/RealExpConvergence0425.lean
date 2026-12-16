import RealExpMesh0420
set_option autoImplicit false
namespace CoefficientPole.RealExpConvergence0425
open CutHost (Point less)
open ModulusZone (Value)
open ExpUniform0420 (HeightWindow)
open MetricChart (Close)
open CompletedDeductiveExp0400 (exp)
open RealGrid (guess)
open RelationalTail (Family)
open RealMeshReverse0420 (increment)

theorem inside {l u : Value} {T : Point} (H : HeightWindow l u T) :
    ClosureTag.Inside l u T :=
  ⟨fun _ P => CutHost.left.mp ((CutHost.cotrans (CutHost.left.mpr P) T).resolve_right H.1),
    fun _ Q => CutHost.right.mp ((CutHost.cotrans (CutHost.left.mpr Q) T).resolve_left H.2)⟩

/-- A uniform mesh cutoff on closed bounded height intervals. Every
    fine finite completed tree and every independent late reading of its
    score converge to the actual exp increment, not to a selected score. -/
theorem uniform (l u : Value) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ (X Y : Point) (S : Family),
      HeightWindow l u X → HeightWindow l u Y →
      RealTagTree0420.Tree (fun T V => V = exp T) m X Y S →
      Close j S (increment exp X Y) := by
  obtain ⟨B,B0,W⟩ := WeightedReal0420.namedBox l u
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  let e := (2*(2*(2*j)))*(B+B)+1
  have E : 0<e := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.mul_nonneg (by decide)
      (Int.mul_nonneg (by decide) (Int.le_of_lt J2)))
      (Int.add_nonneg (Int.le_of_lt B0) (Int.le_of_lt B0))) (by decide)
  obtain ⟨m,M,A⟩ := RealExpMesh0420.uniformMesh l u E
  refine ⟨m,M,fun X Y S HX HY T => ?_⟩
  obtain ⟨H,R,HI,C⟩ := A X Y S HX HY T
  have K := WeightedReal0420.closeCell E J2 C (RealGrid.supply X) (RealGrid.supply Y)
    (WeightedReal0420.ordered (WindowRate.wide (RealTagTree0420.ordered T)))
    (W X Y (inside HX) (inside HY)) R.2 (RealTagTree0420.complete T).2 (Int.le_refl e)
  exact NamedContinuity.join R.1 (NamedContinuity.reverse K) (NamedContinuity.close_of_agree HI J2)

#print axioms inside
#print axioms uniform
end CoefficientPole.RealExpConvergence0425
