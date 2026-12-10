import Std
namespace ProofBridge1300

/- Finite capacity/interval arithmetic only; graph circulation and the
closed-component obstruction used to derive these hypotheses remain hand proofs. -/
theorem splice_interval_capacity (L d a b i : Int)
    (hb : b = a + d - 1)
    (hmeet : ∃ c : Int, a ≤ c ∧ c ≤ b ∧ i + 1 ≤ c ∧ c ≤ i + L - 1) :
    a - L + 1 ≤ i ∧ i ≤ b - 1 ∧
      (b - 1) - (a - L + 1) + 1 = d + L - 2 := by
  obtain ⟨c, ha, hb', hi, hj⟩ := hmeet
  omega

theorem linear_overhead (L m k : Int)
    (h : m - k ≤ (2*L - 2)*k) :
    m ≤ (2*L - 1)*k := by
  calc
    m = (m - k) + k := by omega
    _ ≤ (2*L - 2)*k + k := Int.add_le_add_right h _
    _ = ((2*L - 2) + 1)*k := by rw [Int.add_mul, Int.one_mul]
    _ = (2*L - 1)*k := by congr 1 <;> omega


theorem separated_exceptions (C m U kD kW k : Int)
    (hC : 1 ≤ C) (hW : 0 ≤ kW) (hn : m ≤ U + kW)
    (hu : U ≤ C*kD) (hcap : kD+kW ≤ k) :
    m ≤ C*k := by
  have hw : kW ≤ C*kW := by
    simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right hC hW
  calc
    m ≤ U + kW := hn
    _ ≤ C*kD + C*kW := Int.add_le_add hu hw
    _ = C*(kD+kW) := (Int.mul_add C kD kW).symm
    _ ≤ C*k := Int.mul_le_mul_of_nonneg_left hcap (by omega)

theorem divide_expanded_cut_count (L U kD : Int)
    (hL : 2 ≤ L) (hc : (L-1)*U ≤ (L-1)*(4*kD)) :
    U ≤ 4*kD := Int.le_of_mul_le_mul_left hc (by omega)
end ProofBridge1300

#print axioms ProofBridge1300.splice_interval_capacity
#print axioms ProofBridge1300.linear_overhead
#print axioms ProofBridge1300.separated_exceptions
#print axioms ProofBridge1300.divide_expanded_cut_count

