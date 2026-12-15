import BernsteinLeafScale2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinSignExclusion2125
open BernsteinSplitGeneric2040 (left)
open BernsteinLeafMinimum (leafMin rowMin rowMin_iff)
open BernsteinHomogeneous2120 (left_scale)

theorem mutuallyExclusive (d n : Nat) (c : Nat → Int) :
    ¬ (0<leafMin d n c ∧ 0<leafMin d n (fun i => -c i)) := by
  induction n generalizing c with
  | zero =>
    intro H
    have first := (rowMin_iff (l:=1) c d).mp (Int.add_one_le_of_lt H.1) 0 (Nat.zero_le _)
    have second := (rowMin_iff (l:=1) (fun i => -c i) d).mp (Int.add_one_le_of_lt H.2) 0 (Nat.zero_le _)
    omega
  | succ n ih =>
    intro H
    have A := (Int.le_min.mp (Int.add_one_le_of_lt H.1)).1
    have B := (Int.le_min.mp (Int.add_one_le_of_lt H.2)).1
    apply ih (left d c)
    refine ⟨Int.lt_of_lt_of_le (by decide) A,?_⟩
    have Ln : left d (fun i => -c i) = fun i => -left d c i := by
      funext i
      simpa only [Int.neg_mul,Int.one_mul] using left_scale d c (-1) i
    rw [Ln] at B
    exact Int.lt_of_lt_of_le (by decide) B

#print axioms mutuallyExclusive
end CoefficientPole.BernsteinSignExclusion2125
