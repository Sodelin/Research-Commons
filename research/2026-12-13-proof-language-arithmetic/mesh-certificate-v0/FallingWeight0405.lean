import CompletedConvergenceAlias0110
set_option autoImplicit false
namespace CoefficientPole.FallingWeight0405
open SignedOrderCore (weak)
def fall (n : Nat) : Nat → Int
  | 0 => 1
  | k+1 => Int.ofNat (n-k)*fall n k
def triangle : Nat → Int
  | 0 => 0
  | k+1 => triangle k+Int.ofNat k
private theorem nonnegCast (n : Nat) : 0≤Int.ofNat n := Int.ofNat_le.mpr (Nat.zero_le _)
theorem bounds (n k : Nat) : 0≤fall n k ∧ fall n k≤(Int.ofNat n)^k := by
  induction k with
  | zero => simp [fall]
  | succ k I =>
    rw [fall,Int.pow_succ]
    have H : Int.ofNat (n-k)≤Int.ofNat n := Int.ofNat_le.mpr (Nat.sub_le _ _)
    exact ⟨Int.mul_nonneg (nonnegCast _) I.1,
      Int.le_trans (Int.mul_le_mul_of_nonneg_right H I.1)
        (by rw [Int.mul_comm ((Int.ofNat n)^k)]; exact
          Int.mul_le_mul_of_nonneg_left I.2 (nonnegCast _))⟩
theorem zeroAbove {n k : Nat} (H : n<k) : fall n k=0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [fall,show n-k=0 from Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ H)]
    exact Int.zero_mul _
/-- Missing fraction of a clipped falling product, multiplied by the full
    power denominator. The bound also covers all indices above n. -/
theorem deficit (n k : Nat) :
    Int.ofNat n*((Int.ofNat n)^k-fall n k) ≤ triangle k*(Int.ofNat n)^k := by
  let N : Int := Int.ofNat n
  have NN : 0≤N := nonnegCast n
  change N*(N^k-fall n k)≤triangle k*N^k
  induction k with
  | zero => simp [fall,triangle]
  | succ k I =>
    have B := bounds n k
    let A : Int := Int.ofNat (n-k)
    have DA : N-A≤Int.ofNat k := by
      have L : n≤n-k+k := by omega
      have E : Int.ofNat (n-k+k)=Int.ofNat (n-k)+Int.ofNat k := rfl
      have F : Int.ofNat n≤Int.ofNat (n-k+k) := Int.ofNat_le.mpr L
      rw [E] at F
      change Int.ofNat n-Int.ofNat (n-k)≤Int.ofNat k
      omega
    have S : N^(k+1)-fall n (k+1)=N*(N^k-fall n k)+(N-A)*fall n k := by
      change N^(k+1)-A*fall n k=N*(N^k-fall n k)+(N-A)*fall n k
      rw [Int.pow_succ,Int.mul_comm (N^k),Int.mul_sub,Int.sub_mul]
      omega
    rw [S,Int.mul_add,triangle,Int.pow_succ,Int.mul_comm (N^k),Int.add_mul]
    have D := Int.le_trans (Int.mul_le_mul_of_nonneg_right DA B.1)
      (Int.mul_le_mul_of_nonneg_left B.2 (nonnegCast k))
    have L := Int.mul_le_mul_of_nonneg_left I NN
    have R := Int.mul_le_mul_of_nonneg_left D NN
    have X := Int.add_le_add L R
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using X
#print axioms deficit
end CoefficientPole.FallingWeight0405

