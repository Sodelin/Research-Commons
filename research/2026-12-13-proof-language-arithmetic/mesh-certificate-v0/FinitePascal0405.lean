import FactorialSeries0405
import FallingWeight0405
set_option autoImplicit false
namespace CoefficientPole.FinitePascal0405
open FactorialSeries0405 (fact)
open FallingWeight0405 (fall)

def coeff : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => coeff n (k+1)+coeff n k

theorem shifted (n k : Nat) : fall (n+1) (k+1)=Int.ofNat (n+1)*fall n k := by
  induction k with
  | zero => simp [fall]
  | succ k I =>
    rw [fall,show n+1-(k+1)=n-k from Nat.succ_sub_succ_eq_sub _ _,I]
    rw [show fall n (k+1)=Int.ofNat (n-k)*fall n k from rfl]
    ac_rfl

theorem pascal (n k : Nat) :
    fall (n+1) (k+1)=fall n (k+1)+Int.ofNat (k+1)*fall n k := by
  rw [shifted,fall,←Int.add_mul]
  by_cases H : k≤n
  · have E : Int.ofNat (n+1)=Int.ofNat (n-k)+Int.ofNat (k+1) := by
      rw [←show Int.ofNat ((n-k)+(k+1))=Int.ofNat (n-k)+Int.ofNat (k+1) from rfl]
      congr 1
      omega
    rw [E]
  · rw [FallingWeight0405.zeroAbove (Nat.lt_of_not_ge H)]
    simp

/-- The Pascal coefficient is the exact falling numerator after
    cancellation by the factorial; no integer division is invoked. -/
theorem factorialCoeff (n k : Nat) : fact k * coeff n k = fall n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [coeff,Int.mul_zero,FallingWeight0405.zeroAbove (Nat.zero_lt_succ _)]
  | succ n I =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [coeff,Int.mul_add,I (k+1),pascal]
      rw [show fact (k+1)=Int.ofNat (k+1)*fact k from rfl,Int.mul_assoc,I k]

#print axioms factorialCoeff
end CoefficientPole.FinitePascal0405

