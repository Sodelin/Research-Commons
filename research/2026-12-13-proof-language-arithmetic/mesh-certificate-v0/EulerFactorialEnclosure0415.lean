import EulerFactorialAgreement0410
import FactorialIrrational0410
set_option autoImplicit false
namespace CoefficientPole.EulerFactorialEnclosure0415
open ModulusZone (Value)
open CutHost (rat less)
open DeductiveEuler0340 (e)
open FactorialSeries0405 (fact factPos num partialSum name)
open FactorialIrrational0410 (cap lowerCut upperCut)
open RelationalTail (Sep)
open MovingWindow (Near)
open CutAudit (lt)
open SignedOrderCore (weak)

theorem factorialAtLeast (n : Nat) : Int.ofNat n ≤ fact n := by
  cases n with
  | zero => decide
  | succ m =>
    change Int.ofNat (m+1)≤Int.ofNat (m+1)*fact m
    have P := Int.add_one_le_iff.mpr (factPos m)
    have Q := Int.mul_le_mul_of_nonneg_left P (Int.ofNat_zero_le (m+1))
    simpa only [Int.mul_one,Int.zero_add] using Q

theorem bounds {n : Nat} (N : 2≤n) : e.L (partialSum n) ∧ e.U (cap n) := by
  have F := FactorialSeries0405.supply
  have E := RealGrid.supply e
  have A := EulerFactorialAgreement0410.agrees
  exact ⟨(RealGrid.tests e _).1.mp ((FixedSorted.both F E A _).1.mp (lowerCut n)),
    (RealGrid.tests e _).2.mp ((FixedSorted.both F E A _).2.mp (upperCut N))⟩

theorem width {n : Nat} {k : Int} (K : 0<k) (N : k<fact n) :
    Near k (partialSum n) (cap n) := by
  constructor
  · intro H
    change fact n*fact n ≤ k*((num n+1)*fact n-num n*fact n) at H
    rw [Int.add_mul,Int.one_mul,show num n*fact n+fact n-num n*fact n=fact n by omega] at H
    exact Int.not_le_of_gt N (Int.le_of_mul_le_mul_right H (factPos n))
  · intro H
    have P := RelationalTail.pos K H
    change (num n+1)*fact n<num n*fact n at P
    rw [Int.add_mul,Int.one_mul] at P
    have Q := factPos n
    omega

/-- Any precision is certified directly by factorial bounds for the
    coordinate of the already constructed Euler point. -/
theorem arbitrary {k : Int} (K : 0<k) :
    let n := max 2 (k.toNat+1)
    e.L (partialSum n) ∧ e.U (cap n) ∧ Near k (partialSum n) (cap n) := by
  let n := max 2 (k.toNat+1)
  have P : k<Int.ofNat n := by
    have M := Int.ofNat_le.mpr (Nat.le_max_right 2 (k.toNat+1))
    change ((k.toNat+1:Nat):Int)≤Int.ofNat n at M
    rw [Int.natCast_add,Int.toNat_of_nonneg (weak K)] at M
    omega
  have R := bounds (Nat.le_max_left 2 (k.toNat+1))
  exact ⟨R.1,R.2,width K (Int.lt_of_lt_of_le P (factorialAtLeast n))⟩

def decimalLow : Value := ⟨2718281828459,1000000000000,by decide⟩
def decimalHigh : Value := ⟨2718281828460,1000000000000,by decide⟩

theorem twelveDecimals : less (rat decimalLow) e ∧ less e (rat decimalHigh) := by
  have H := bounds (show 2≤16 by decide)
  have L : WindowSlope.le decimalLow (partialSum 16) := by decide
  have U : WindowSlope.le (cap 16) decimalHigh := by decide
  exact ⟨CutHost.left.mpr (CutAudit.down e.core L H.1),CutHost.right.mpr (CutAudit.up e.core U H.2)⟩

#print axioms arbitrary
#print axioms twelveDecimals
end CoefficientPole.EulerFactorialEnclosure0415
