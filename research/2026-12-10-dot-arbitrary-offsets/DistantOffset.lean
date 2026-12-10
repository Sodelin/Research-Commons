import Lean
namespace ProofBridge.Observability
theorem distantOffsetSeparates (S t A B i j : Int)
    (hA0 : 0 ≤ A) (hAS : A ≤ S) (hB0 : 0 ≤ B) (hBS : B ≤ S)
    (ht : S < t) (heq : A - i*t = B - j*t) : i = j ∧ A = B := by
  have ht0 : 0 ≤ t := by omega
  have hij : i = j := by
    by_cases hlt : i < j
    · have h : (i+1)*t ≤ j*t :=
        Int.mul_le_mul_of_nonneg_right (by omega) ht0
      rw [Int.add_mul, Int.one_mul] at h
      omega
    · by_cases hgt : j < i
      · have h : (j+1)*t ≤ i*t :=
          Int.mul_le_mul_of_nonneg_right (by omega) ht0
        rw [Int.add_mul, Int.one_mul] at h
        omega
      · omega
  subst j
  exact ⟨rfl, by omega⟩
theorem tailPrefixStrict (j k S A B : Int)
    (hj : 0 < j) (hk : 0 < k)
    (hA : j * (S-A) ≤ k*A)
    (hB : k*B ≤ j * (S-B))
    (hStrict : j * (S-A) < k*A ∨ k*B < j * (S-B)) : B < A := by
  rw [Int.mul_sub] at hA hB
  have hgap : (j+k)*B < (j+k)*A := by
    rw [Int.add_mul, Int.add_mul]
    rcases hStrict with h | h
    · rw [Int.mul_sub] at h
      omega
    · rw [Int.mul_sub] at h
      omega
  by_cases h : B < A
  · exact h
  · have h' : (j+k)*A ≤ (j+k)*B :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

end ProofBridge.Observability
